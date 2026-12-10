import LeanPapers.DirectSums.Risk.SequentialStage
import LeanPapers.DirectSums.Risk.Bayes
import Mathlib.Data.Real.Sqrt

/-! Conditional centering and stopping inequalities from Appendix B. -/

open scoped BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Y : Type*} [Fintype Y]

/-- Squared Euclidean distance of two simplex vectors is bounded by their disagreement. -/
theorem simplex_sq_distance_le (p q : Law Y) :
    (∑ y, (p.mass y - q.mass y) ^ 2) ≤ 2 * (1 - ∑ y, p.mass y * q.mass y) := by
  have hp : (∑ y, p.mass y ^ 2) ≤ 1 := by
    rw [← p.sum_mass]
    exact Finset.sum_le_sum (fun y _ => by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (p.mass_le_one y) (p.mass_nonneg y))
  have hq : (∑ y, q.mass y ^ 2) ≤ 1 := by
    rw [← q.sum_mass]
    exact Finset.sum_le_sum (fun y _ => by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (q.mass_le_one y) (q.mass_nonneg y))
  have h : (∑ y, (p.mass y - q.mass y) ^ 2) =
      (∑ y, p.mass y ^ 2) + (∑ y, q.mass y ^ 2) - 2 * (∑ y, p.mass y * q.mass y) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  linarith

/-- For a hit vector with total mass `v`, the conditional residual from its normalized
predictive vector is controlled by the square root of two independent hits' conflict mass. -/
theorem hit_residual_le_sqrt_conflict {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (hsv : s ≤ v ^ 2) :
    v - s / v ≤ Real.sqrt (v ^ 2 - s) := by
  have h₀ : 0 ≤ v - s / v := by
    have h := (div_le_iff₀ hv).2 (show s ≤ v * v by simpa only [pow_two] using hsv)
    linarith
  have h₁ : v - s / v ≤ v := by linarith [div_nonneg hs hv.le]
  apply (Real.le_sqrt h₀ (sub_nonneg.mpr hsv)).2
  have hmul := mul_le_mul_of_nonneg_left h₁ h₀
  have he : (s / v) * v = s := div_mul_cancel₀ s hv.ne'
  nlinarith

variable [Nonempty Y]

/-- Centered score of a predictive probability vector under the adversary's current prior. -/
def centeredStageScore (q : Law (Option Y)) (g : Law Y) (a : Option Y) : ℝ :=
  stageCharge g a - q.expect (stageCharge g)

omit [Nonempty Y] in
theorem centeredStageScore_expect_zero (q : Law (Option Y)) (g : Law Y) :
    q.expect (centeredStageScore q g) = 0 := by
  let c := q.expect (stageCharge g)
  have he : q.expect (fun a => stageCharge g a - c) = c - q.expect (fun _ => c) := by
    simp only [Law.expect, mul_sub, Finset.sum_sub_distrib, c]
  rw [Law.expect_const] at he
  change q.expect (fun a => stageCharge g a - c) = 0
  rw [he, sub_self]

/-- On a hit the centered residual is at most `1 - g(a)`; on a miss it is nonpositive.
This pointwise inequality implies the conditional centering bound after averaging. -/
theorem centeredStageScore_residual (q : Law (Option Y)) (g : Law Y) (a : Option Y)
    (hit : Bool) :
    (if hit then (1 : ℝ) else 0) - maxLabelMass q - centeredStageScore q g a ≤
      if hit then 1 - stageCharge g a else 0 := by
  have hbound := expected_stageCharge_le_maxLabelMass q g
  have ha : 0 ≤ stageCharge g a := by
    cases a with
    | none => exact le_rfl
    | some y => exact g.mass_nonneg y
  unfold centeredStageScore
  cases hit <;> simp <;> linarith

/-- At the paper's stopping threshold the chosen mixture suppresses the conditional residual.
Its change in squared norm, after multiplying by the baseline, costs at most `2 * c`. -/
theorem freeze_mixture_bounds {b v c : ℝ} (hb : 0 < b) (hv : v ≤ b / 4)
    (hc₀ : 0 ≤ c) (hcv : c ≤ v) :
    let δ := 2 * c / b
    0 ≤ δ ∧ δ ≤ 1 / 2 ∧ (1 - δ) * c + δ * (v - b) ≤ 0 ∧ 2 * b * δ ^ 2 ≤ 2 * c := by
  let δ := 2 * c / b
  have h₀ : 0 ≤ δ := div_nonneg (by positivity) hb.le
  have h₁ : δ ≤ 1 / 2 := by
    change 2 * c / b ≤ 1 / 2
    exact (div_le_iff₀ hb).2 (by linarith)
  have he : δ * b = 2 * c := div_mul_cancel₀ _ hb.ne'
  have hres : (1 - δ) * c + δ * (v - b) ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hv h₀
    nlinarith [mul_nonneg h₀ hc₀]
  have hvar : 2 * b * δ ^ 2 ≤ 2 * c := by
    have h := mul_le_mul_of_nonneg_right h₁ hc₀
    calc
      _ = 2 * δ * (δ * b) := by ring
      _ = 2 * δ * (2 * c) := by rw [he]
      _ ≤ _ := by nlinarith
  exact ⟨h₀, h₁, hres, hvar⟩

end LeanPapers.DirectSums.Risk
