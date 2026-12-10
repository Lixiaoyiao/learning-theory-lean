import LeanPapers.DirectSums.Risk.FixedMarginalCofullSeededSingle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! The diagonal asymptotic separation of Appendix A.1. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Filter
open scoped Topology

private theorem markedRisk_ratio_zero (single square : ℕ → ℝ)
    (hSingle : ∀ n, single n = (1/2)^(n+1)*(1/2))
    (hSquare : ∀ n, 0 ≤ square n ∧ square n ≤ (1/2)^(n+1)) :
    Tendsto (fun n => square n / min 1 ((n+1 : ℝ) * single n)) atTop (𝓝 0) := by
  have hSmall (n : ℕ) : (n+1 : ℝ) * ((1/2 : ℝ)^(n+1)*(1/2)) ≤ 1 := by
    have hN : (n+1 : ℝ) ≤ (2 : ℝ)^(n+1) := by exact_mod_cast (show n+1 < (2 : ℕ)^(n+1) from Nat.lt_two_pow_self).le
    have hE : (2 : ℝ)^(n+1) * (1/2 : ℝ)^(n+1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ ≤ (2 : ℝ)^(n+1) * ((1/2 : ℝ)^(n+1)*(1/2)) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = 1/2 := by rw [← mul_assoc,hE,one_mul]
      _ ≤ _ := by norm_num
  have hDen (n : ℕ) : min 1 ((n+1 : ℝ) * single n) =
      (n+1 : ℝ) * ((1/2 : ℝ)^(n+1)*(1/2)) := by
    rw [hSingle,min_eq_right (hSmall n)]
  refine squeeze_zero (g := fun n : ℕ => 2/(n+1 : ℝ)) (fun n => ?_) (fun n => ?_) ?_
  · rw [hDen]
    exact div_nonneg (hSquare n).1 (by positivity)
  · rw [hDen]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (1/2 : ℝ)^(n+1) := (hSquare n).2
      _ = 2 / (n+1 : ℝ) * ((n+1 : ℝ) * ((1/2 : ℝ)^(n+1)*(1/2))) := by
        field_simp
  · exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- The deterministic direct-product risk is asymptotically smaller
than the linear single-task amplification when the number of factors
equals the sample size. -/
theorem markedDeterministicRisk_ratio_zero :
    Tendsto (fun n : ℕ =>
      markedDeterministicProductMinimax (n+1) (n+1) /
        min 1 ((n+1 : ℝ) * markedDeterministicMinimax (n+1))) atTop (𝓝 0) := by
  apply markedRisk_ratio_zero _ _ markedDeterministicMinimax_exact
  intro n
  obtain ⟨hL,hU⟩ := markedDeterministicProductMinimax_bounds n n
  exact ⟨(by positivity : 0 ≤ (1/2 : ℝ)^(n+1)*(1/2)).trans hL,hU⟩

/-- The same diagonal separation holds in the independent-seed model. -/
theorem markedSeededRisk_ratio_zero :
    Tendsto (fun n : ℕ =>
      markedSeededProductMinimax (n+1) (n+1) /
        min 1 ((n+1 : ℝ) * markedSeededSingleMinimax (n+1))) atTop (𝓝 0) := by
  apply markedRisk_ratio_zero _ _ markedSeededSingleMinimax_exact
  intro n
  obtain ⟨hL,hU⟩ := markedSeededProductMinimax_bounds n n
  exact ⟨(by positivity : 0 ≤ (1/2 : ℝ)^(n+1)*(1/2)).trans hL,hU⟩

end LeanPapers.DirectSums.Risk.CofullMarker
