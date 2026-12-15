import Juntas.Trajectory
import Juntas.Bernoulli
import Juntas.Padding
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Simulating a vanishing-correlation transition from independent
labeled examples. Every call reads at most the specified trial count. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas
variable {X : Type} [Fintype X]

def tries (μ : Law X) (a : X → ℝ) (ha : Test a) (base : Law X) : ℕ → Law X
  | 0 => base
  | t+1 => μ.bind fun z => (coin (a z) (ha z).1 (ha z).2).bind fun b =>
      if b then Law.point z else tries μ a ha base t

theorem tries_formula {μ ν : Law X} {a : X → ℝ} (ha : Test a) (base : Law X)
    {p : ℝ} (he : ∀ z, μ.w z * a z = p * ν.w z) (t : ℕ) (g : X → ℝ) :
    (tries μ a ha base t).mean g =
      ν.mean g + (1-p)^t * (base.mean g - ν.mean g) := by
  induction t with
  | zero => simp [tries]
  | succ t ih =>
    let T := (tries μ a ha base t).mean g
    have hx (z) : ((coin (a z) (ha z).1 (ha z).2).bind
        (fun b => if b then Law.point z else tries μ a ha base t)).mean g =
        a z * g z + (1-a z)*T := by
      rw [Law.mean_bind,Law.mean,Fintype.sum_bool]
      simp only [coin,if_true,Bool.false_eq_true,if_false,Law.mean_point]
      rfl
    have ha' (u : X → ℝ) : μ.mean (fun z => a z * u z) = p * ν.mean u := by
      simp only [Law.mean,mul_sum,← mul_assoc,he]
    rw [tries,Law.mean_bind]
    simp_rw [hx]
    rw [Law.mean_add,ha',Law.mean_mul,Law.mean_sub,Law.mean_const]
    have hh : μ.mean a = p := by simpa using ha' (fun _ => 1)
    rw [hh,show T = _ from ih,pow_succ]
    ring

theorem tries_close {μ ν : Law X} {a : X → ℝ} (ha : Test a) (base : Law X)
    {p : ℝ} (hp : p ≤ 1) (he : ∀ z, μ.w z * a z = p * ν.w z) (t : ℕ) :
    Close ((1-p)^t) (tries μ a ha base t) ν := by
  intro g hg
  rw [tries_formula ha base he,add_sub_cancel_left,abs_mul,abs_of_nonneg
    (pow_nonneg (sub_nonneg.mpr hp) t)]
  refine mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hp) t) ?_
  obtain ⟨ha₀,ha₁⟩ := base.test_mean hg
  obtain ⟨hb₀,hb₁⟩ := ν.test_mean hg
  rw [abs_le]
  constructor <;> linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ}
  (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (h : Fintype.card ι * ρ ≤ 1)

def keepStep (ρ : ℝ) (x y : Cube ι) :=
  (∏ i, (1 + ρ * signBit (x i) * signBit (y i))) / 4

include h₀ h₁ h in
omit [DecidableEq ι] in
theorem keepStep_range (x : Cube ι) : Test (keepStep ρ x) := by
  intro y
  have hb (i : ι) : 0 ≤ 1 + ρ * signBit (x i) * signBit (y i) ∧
      1 + ρ * signBit (x i) * signBit (y i) ≤ exp ρ := by
    cases x i <;> cases y i <;> simp [signBit] <;> constructor <;> linarith [add_one_le_exp ρ]
  unfold keepStep
  constructor
  · exact div_nonneg (prod_nonneg fun i _ => (hb i).1) (by norm_num)
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
  refine le_trans (prod_le_prod (fun i _ => (hb i).1) (fun i _ => (hb i).2)) ?_
  rw [prod_const,card_univ,← exp_nat_mul]
  exact (exp_le_exp.mpr h).trans (by linarith [exp_one_lt_three])

theorem step_weight (x y : Cube ι) : (noiseStep h₀ h₁ x).w y =
    (noiseLaw ρ h₀ h₁ ι).w (shift x y) := by
  have he : (fun z => shift x z = y) = fun z => z = shift x y := by
    funext z
    apply propext
    constructor
    · rintro rfl; rw [← shift_assoc,shift_cancel,zeros_shift]
    · rintro rfl; rw [← shift_assoc,shift_cancel,zeros_shift]
  rw [noiseStep,Law.map_w,he,Law.prob_point]

theorem step_importance (x y : Cube ι) :
    (Law.uniform _).w y * keepStep ρ x y = 1/4 * (noiseStep h₀ h₁ x).w y := by
  rw [step_weight]
  simp only [keepStep,Law.uniform,Cube,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,noiseLaw,Law.piLaw,noiseBit,shift,signBit_xor,prod_div_distrib,
    prod_const,card_univ,mul_assoc]
  ring

def refusedStep (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (h : Fintype.card ι * ρ ≤ 1)
    (t : ℕ) (x : Cube ι) :=
  tries (Law.uniform _) (keepStep ρ x) (keepStep_range h₀ h₁ h x) (Law.point x) t

theorem rejection_transition (t : ℕ) (x : Cube ι) :
    Close ((3/4)^t) (refusedStep h₀ h₁ h t x) (noiseStep h₀ h₁ x) := by
  rw [show (3:ℝ)/4 = 1-1/4 by norm_num]
  exact tries_close _ _ (by norm_num) (step_importance h₀ h₁ x) t

end Juntas
