import A4NamedCircleLowerPartitionedRules
import A4NamedCircleAsymptotic

/-! The normalized cost of geometric risk caps is exactly geometric. -/

open LeanPapers.DirectSums.Risk.StandardCircle
open scoped ENNReal

noncomputable section

namespace A4MarkedCircle

private theorem ofReal_isolatedCircleMass (n : ℕ) :
    ENNReal.ofReal ((isolatedCircleMass n : ℚ) : ℝ) =
      ((n+1 : ℕ) : ℝ≥0∞) * singleCircleWeight dyadicWeights n := by
  unfold isolatedCircleMass
  push_cast
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num [singleCircleWeight,dyadicWeights,ENNReal.ofReal_div_of_pos,mul_assoc]
  have hNat : ENNReal.ofReal ((n:ℝ)+1) = (n:ℝ≥0∞)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using ENNReal.ofReal_natCast (n+1)
  rw [hNat]

/-- After dividing by the ambiguous-event mass and both fixed Markov
factors, a dyadic cap costs exactly sixteen times its dyadic multiplier. -/
theorem namedCircleFailureCost_dyadic (k n : ℕ) :
    namedCircleFailureCost n ((1/2 : ℚ)^k * isolatedCircleMass n) =
      16 * ((1/2 : ℝ≥0∞)^k) := by
  let mass : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞) * singleCircleWeight dyadicWeights n
  have hNe : mass ≠ 0 := mul_ne_zero (by simp) (singleCircleWeight_pos dyadicWeights n).ne'
  have hFin : mass ≠ ∞ := by
    rw [← show ENNReal.ofReal ((isolatedCircleMass n : ℚ) : ℝ) = mass from ofReal_isolatedCircleMass n]
    exact ENNReal.ofReal_ne_top
  have hCast : (((1/2 : ℚ)^k : ℚ) : ℝ) = (1/2 : ℝ)^k := by
    push_cast
    rfl
  have hDyadic : ENNReal.ofReal ((1/2 : ℝ)^k) = ((1/2 : ℝ≥0∞)^k) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [ENNReal.ofReal_div_of_pos]
  unfold namedCircleFailureCost
  rw [Rat.cast_mul,hCast,← mul_assoc,ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (8 * (1/2 : ℝ)^k) * ENNReal.ofReal ((isolatedCircleMass n : ℚ) : ℝ) / mass / (1/2) = _
  rw [show ENNReal.ofReal ((isolatedCircleMass n : ℚ) : ℝ) = mass from ofReal_isolatedCircleMass n,
    ENNReal.mul_div_cancel_right hNe hFin,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),hDyadic]
  have hHalf : ((1/2 : ℝ≥0∞))⁻¹ = 2 := by simp [one_div]
  rw [div_eq_mul_inv,hHalf]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [mul_right_comm]
  norm_num

theorem namedCircleFailureCost_dyadic_summable :
    (∑' k : ℕ, 16 * ((1/2 : ℝ≥0∞)^k)) ≠ ∞ := by
  rw [ENNReal.tsum_mul_left]
  simpa only [one_div,ENNReal.tsum_geometric_two] using
    (ENNReal.mul_ne_top (by simp : (16 : ℝ≥0∞) ≠ ∞) (by simp : (2 : ℝ≥0∞) ≠ ∞))

#print axioms namedCircleFailureCost_dyadic
#print axioms namedCircleFailureCost_dyadic_summable

end A4MarkedCircle
