import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two scalar summations in the adaptive increment bound. -/

open scoped BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem fourRoot_half_pow (j : ℕ) :
    Real.sqrt (Real.sqrt ((1/2 : ℝ)^j)) = Real.exp (-(j : ℝ)*Real.log 2/4) := by
  have he : (1/2 : ℝ)^j = Real.exp (-(j : ℝ)*Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), ← inv_pow, one_div]
  rw [he]
  simp only [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

/-- The square-root entropy–variance terms are summable uniformly in the number of scales. -/
theorem dyadicEntropy_sqrt_sum_le (J : ℕ) :
    (∑ j ∈ Finset.range J, Real.sqrt (((j : ℝ)+2)^5 * Real.sqrt ((1/2 : ℝ)^j))) ≤
      (6 * 32^3 * Real.exp (1/16)) / (1 - Real.exp (-(1/16))) := by
  let r := Real.exp (-(1/16 : ℝ))
  let C := 6 * (32 : ℝ)^3 * Real.exp (1/16)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hjle (j : ℕ) : Real.sqrt (((j : ℝ)+2)^5 * Real.sqrt ((1/2 : ℝ)^j)) ≤ C*r^j := by
    let z := (j : ℝ)+2
    have hz : 1 ≤ z := by unfold z; linarith [show 0 ≤ (j : ℝ) by positivity]
    have hroot : Real.sqrt (z^5) ≤ z^3 := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact pow_le_pow_right₀ hz (by decide)
    have hpoly : z^3 ≤ 6*(32 : ℝ)^3 * Real.exp (z/32) := by
      have h := Real.pow_div_factorial_le_exp (z/32) (by positivity) 3
      rw [div_pow, div_div] at h
      have h' := (div_le_iff₀ (show 0 < (32 : ℝ)^3 * (Nat.factorial 3 : ℝ) by positivity)).mp h
      norm_num [Nat.factorial] at h' ⊢
      linarith only [h']
    have hlog : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp : z/32 - (j : ℝ)*Real.log 2/4 ≤ 1/16 - (j : ℝ)*(1/16) := by
      unfold z
      nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (j : ℝ) by positivity), show 0 ≤ (j : ℝ) by positivity]
    calc
      _ = Real.sqrt (z^5) * Real.exp (-(j : ℝ)*Real.log 2/4) := by
        rw [Real.sqrt_mul (show 0 ≤ z^5 by positivity), fourRoot_half_pow]
      _ ≤ (6*(32 : ℝ)^3 * Real.exp (z/32)) * Real.exp (-(j : ℝ)*Real.log 2/4) :=
        mul_le_mul_of_nonneg_right (hroot.trans hpoly) (Real.exp_pos _).le
      _ = (6*(32 : ℝ)^3) * Real.exp (z/32 - (j : ℝ)*Real.log 2/4) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        congr 1
        ring
      _ ≤ (6*(32 : ℝ)^3) * Real.exp (1/16 - (j : ℝ)*(1/16)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = C*r^j := by
        unfold C r
        have he : (1/16 : ℝ)-(j : ℝ)*(1/16) = 1/16+(j : ℝ)*(-(1/16)) := by ring
        rw [he, Real.exp_add, Real.exp_nat_mul]
        ring
  have hgeom : (∑ j ∈ Finset.range J, r^j) ≤ 1/(1-r) := by
    apply (le_div_iff₀ (sub_pos.mpr hr₁)).mpr
    rw [geom_sum_mul_of_le_one hr₁.le]
    exact sub_le_self _ (pow_nonneg hr.le _)
  rw [show (6 * 32^3 * Real.exp (1/16))/(1 - Real.exp (-(1/16))) = C*(1/(1-r)) by unfold C r; ring]
  calc
    _ ≤ ∑ j ∈ Finset.range J, C*r^j := Finset.sum_le_sum (fun j _ => hjle j)
    _ = C*(∑ j ∈ Finset.range J, r^j) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (by unfold C; positivity)

/-- A sixth power of the cut-off scale is bounded by the square root of its dyadic cardinal scale. -/
theorem dyadicEntropy_cutoff_pow_le (J : ℕ) :
    ((J : ℝ)+1)^6 ≤ (720 * 8^6 * Real.exp (1/8)) * Real.sqrt ((2 : ℝ)^J) := by
  let z := (J : ℝ)+1
  have hpoly : z^6 ≤ 720*(8 : ℝ)^6 * Real.exp (z/8) := by
    have h := Real.pow_div_factorial_le_exp (z/8) (by positivity) 6
    rw [div_pow, div_div] at h
    have h' := (div_le_iff₀ (show 0 < (8 : ℝ)^6 * (Nat.factorial 6 : ℝ) by positivity)).mp h
    norm_num [Nat.factorial] at h' ⊢
    linarith only [h']
  have hroot : Real.exp ((J : ℝ)/8) ≤ Real.sqrt ((2 : ℝ)^J) := by
    have he : (2 : ℝ)^J = Real.exp ((J : ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [he, Real.sqrt_eq_rpow, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have hlog : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (J : ℝ) by positivity), show 0 ≤ (J : ℝ) by positivity]
  calc
    _ ≤ 720*(8 : ℝ)^6 * Real.exp (z/8) := hpoly
    _ = (720*(8 : ℝ)^6*Real.exp (1/8))*Real.exp ((J : ℝ)/8) := by
      unfold z
      rw [add_div, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

end LeanPapers.DirectSums.Risk
