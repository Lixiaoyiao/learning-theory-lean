import Juntas.Search
import Juntas.Interpolation
import Mathlib.Data.Nat.Choose.Bounds

/-! Concrete large-n bounds avoiding an asymptotic sample slack assumption. -/
open Finset Real
noncomputable section
namespace Juntas
variable {ι : Type} [Fintype ι] {n r L d K : ℕ}

theorem dim_le (d : ℕ) (hn : 1 ≤ n) : dimPoly n d ≤ (d+1)*n^d := by
  calc
    _ ≤ ∑ _j ∈ range (d+1), n^d :=
      sum_le_sum fun j hj => (Nat.choose_le_pow n j).trans
        (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp

theorem probes_le (ι : Type) [Fintype ι] (K : ℕ) :
    (probes ι K).card ≤ dimPoly (Fintype.card ι) K := by
  rw [← dim_monomials]
  exact card_le_card fun _ hs => mem_monomials.mpr (mem_probes.mp hs).2

theorem polynomial_slack {t : ℕ} (ht : 64 ≤ t) :
    2 * (2*t+2)^5 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hu : 10 * (2*(t+1)+2) ≤ 11 * (2*t+2) := by omega
    have he := Nat.pow_le_pow_left hu 5
    rw [mul_pow,mul_pow] at he
    rw [pow_succ (2:ℕ) t]
    linarith [show 0 ≤ (2*t+2)^5 by omega]

theorem poly_exp_slack (hl : 128 ≤ L) (hd : d*d ≤ L) :
    2 * (L+1)^5 * 2^d ≤ 2^L := by
  have hh : d ≤ L/2 := by
    by_cases h : d ≤ 1
    · omega
    have : 2*d ≤ d*d := Nat.mul_le_mul_right d (by omega)
    omega
  calc
    _ ≤ 2 * (2*(L/2)+2)^5 * 2^d := by gcongr; omega
    _ ≤ 2^(L/2)*2^d := Nat.mul_le_mul_right _ (polynomial_slack (by omega))
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem samples_slack (hl : 128 ≤ L) (hd : d*d ≤ L) (hn : 2^L ≤ n) :
    (L+1)^5 + (L+1)^5 * 2^d * n^d ≤ n^(d+1) := by
  have ht : 1 ≤ n := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans hn
  have hh : 1 ≤ 2^d * n^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ 2 * (L+1)^5 * 2^d * n^d := by
      have hu := Nat.mul_le_mul_left ((L+1)^5) hh
      linarith
    _ ≤ n * n^d := Nat.mul_le_mul_right _ ((poly_exp_slack hl hd).trans hn)
    _ = _ := by rw [pow_succ']

theorem logarithm_probe {M : ℕ} (hl : 128 ≤ L)
    (hn : 1 ≤ n) (hu : n ≤ 2^(L+1)) (hk : K ≤ L)
    (hM : M ≤ dimPoly n K) :
    log (12*M) ≤ 3 * ((L:ℝ)+1)^2 := by
  by_cases hm : M = 0
  · simp [hm]; positivity
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (128:ℝ) ≤ L := by exact_mod_cast hl
  have h₁ : (K:ℝ) ≤ L := by exact_mod_cast hk
  have hu' : (n:ℝ) ≤ (2:ℝ)^(L+1) := by exact_mod_cast hu
  have hlog : log (n:ℝ) ≤ (L:ℝ)+1 := by
    refine le_trans (log_le_log hp hu') ?_
    rw [log_pow,Nat.cast_add,Nat.cast_one]
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith
  have hM' : (M:ℝ) ≤ ((K:ℝ)+1)*(n:ℝ)^K := by exact_mod_cast hM.trans (dim_le K hn)
  refine le_trans (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hM'
    (by norm_num : (0:ℝ) ≤ 12))) ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow]
  have hk' := Real.log_le_sub_one_of_pos (show 0 < (K:ℝ)+1 by positivity)
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < 12 by norm_num)
  have hm' : (K:ℝ) * log n ≤ (L:ℝ) * ((L:ℝ)+1) :=
    mul_le_mul h₁ hlog (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
  linarith [sq_nonneg (L:ℝ)]

theorem fit_budget_bound (hl : 128 ≤ L) (hr : r ≤ L) (hd : d ≤ L)
    (hn : 1 ≤ n) : fitBudget r d (dimPoly n d) ≤
      ((L+1)^5*2^d*n^d : ℕ) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (128:ℝ) ≤ L := by exact_mod_cast hl
  have h₁ : (d:ℝ) ≤ L := by exact_mod_cast hd
  have h₂ : (r:ℝ) ≤ L := by exact_mod_cast hr
  have he : (dimPoly n d:ℝ) ≤ ((d:ℝ)+1)*(n:ℝ)^d := by exact_mod_cast dim_le d hn
  have ht : (dimPoly n d:ℝ)*log 2 + log 6 ≤ ((L:ℝ)+1)^2 * (n:ℝ)^d := by
    have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hl₆ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)
    have hu := one_le_pow₀ hp (n := d)
    have hx : ((d:ℝ)+1)+5 ≤ ((L:ℝ)+1)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx (show (0:ℝ) ≤ (n:ℝ)^d by positivity),
      mul_le_mul_of_nonneg_left hl₂ (show (0:ℝ) ≤ dimPoly n d by positivity)]
  unfold fitBudget
  push_cast
  calc
    _ ≤ ((L:ℝ)+1) * 2^d * (((L:ℝ)+1)^2 * (n:ℝ)^d) := by
      exact mul_le_mul (by gcongr) ht
        (by positivity) (by positivity)
    _ = ((L:ℝ)+1)^3 * 2^d * n^d := by ring
    _ ≤ _ := by gcongr <;> linarith

end Juntas
