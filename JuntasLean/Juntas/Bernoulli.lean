import Juntas.Binary
import Juntas.Experiments
import Mathlib.Algebra.Order.Ring.Pow

/-! Independent binary noise and Hamming truncation. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def coin (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : Law Bool where
  w x := if x then η else 1-η
  nonneg x := by cases x <;> simp [h₀,h₁]
  total := by rw [Fintype.sum_bool]; simp

def errors (ι : Type) [Fintype ι] [DecidableEq ι]
    (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : Law (Cube ι) :=
  Law.piLaw (fun _ => coin η h₀ h₁)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)

theorem errors_zero (ι : Type) [Fintype ι] [DecidableEq ι] :
    (errors ι η h₀ h₁).w (zeros ι) = (1-η)^Fintype.card ι := by
  simp [errors,Law.piLaw,coin,zeros]

theorem errors_zero_lb (ι : Type) [Fintype ι] [DecidableEq ι] :
    1 - Fintype.card ι * η ≤ (errors ι η h₀ h₁).w (zeros ι) := by
  rw [errors_zero]
  simpa only [mul_neg, sub_eq_add_neg] using
    one_add_mul_le_pow (by linarith : -2 ≤ -η) (Fintype.card ι)

theorem errors_point_le (x : Cube ι) :
    (errors ι η h₀ h₁).w x ≤ η ^ wt x := by
  change (∏ i, if x i then η else 1-η) ≤ _
  rw [prod_ite,prod_const,prod_const]
  change η^wt x * (1-η)^_ ≤ η^wt x
  apply mul_le_of_le_one_right (pow_nonneg h₀ _)
  exact pow_le_one₀ (by linarith) (by linarith)

theorem errors_tail (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    (errors ι η h₀ h₁).prob (fun x => t < wt x) ≤
      (2:ℝ)^(Fintype.card ι)*η^(t+1) := by
  unfold Law.prob Law.mean
  calc
    _ ≤ ∑ _x : Cube ι, η^(t+1) := by
      apply sum_le_sum
      intro x _
      dsimp only
      split
      · rename_i hx
        rw [mul_one]
        exact (errors_point_le h₀ h₁ x).trans (pow_le_pow_of_le_one h₀ h₁ hx)
      rw [mul_zero]
      positivity
    _ = _ := by simp [Cube]

def capErrors (t : ℕ) (x : Cube ι) : Cube ι := if wt x ≤ t then x else zeros ι

omit [DecidableEq ι] in
theorem capErrors_wt (t : ℕ) (x : Cube ι) : wt (capErrors t x) ≤ t := by
  unfold capErrors
  split <;> simp_all

omit [DecidableEq ι] in
theorem capErrors_zero (t : ℕ) : capErrors t (zeros ι) = zeros ι := by
  simp [capErrors]

theorem capped_safe (t : ℕ) {x : Cube ι} (hx : 0 <
    ((errors ι η h₀ h₁).map (capErrors t)).w x) : wt x ≤ t := by
  by_contra! h
  have he (y : Cube ι) : capErrors t y ≠ x := by
    intro hh
    exact h.not_ge (hh ▸ capErrors_wt t y)
  have hz : ((errors ι η h₀ h₁).map (capErrors t)).w x = 0 := by
    rw [← Law.prob_point,Law.prob_map]
    simp [Law.prob,he]
  exact hx.ne' hz

theorem capped_zero_lb (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    1 - Fintype.card ι * η ≤ ((errors ι η h₀ h₁).map (capErrors t)).w (zeros ι) := by
  rw [← Law.prob_point,Law.prob_map]
  have h := errors_zero_lb h₀ h₁ ι
  rw [← Law.prob_point] at h
  exact h.trans (Law.prob_mono _ fun x hx => by rw [hx,capErrors_zero])

end Juntas
