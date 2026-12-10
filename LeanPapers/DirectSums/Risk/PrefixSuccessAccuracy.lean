import LeanPapers.DirectSums.Risk.TargetwisePrefixDensities
import LeanPapers.DirectSums.Risk.TargetwiseMinimaxTensorization

/-! Passing from realized prefix weights to the targetwise minimax objective. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {I X A Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A rule that realizes the measurable scores on each target path attains the
abstract lower bounds on accuracy. The pathwise exceptional sets may differ. -/
theorem achievable_of_realized_scores (μ : Measure X) [IsProbabilityMeasure μ]
    (train : I → X → A) (label : I → X → Y) (K : X → A → Measure Y)
    (w : I → X → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a)
    (hM : ∀ i, Measurable (w i)) (hOne : ∀ i, w i ≤ᵐ[μ] 1)
    (hLevel : ∀ i, ENNReal.ofReal a ≤ ∫⁻ x, w i x ∂μ)
    (hProb : ∀ x o, IsProbabilityMeasure (K x o))
    (hScore : ∀ i, (fun x => K x (train i x) {label i x}) =ᵐ[μ] w i) :
    a ∈ FinitePrior.achievable μ (fun x i => train i x) (fun x i => label i x) := by
  have he (i : I) : (fun x => (K x (train i x)).real {label i x}) =ᵐ[μ]
      fun x => (w i x).toReal := (hScore i).mono (fun _ h => congrArg ENNReal.toReal h)
  have hFin (i : I) : ∀ᵐ x ∂μ, w i x < ∞ := (hOne i).mono (fun _ h => h.trans_lt ENNReal.one_lt_top)
  refine ⟨K,⟨hProb,fun i => (hM i).ennreal_toReal.aestronglyMeasurable.congr (he i).symm⟩,fun i => ?_⟩
  change a ≤ ∫ x, (K x (train i x)).real {label i x} ∂μ
  rw [integral_congr_ae (he i),integral_toReal (hM i).aemeasurable (hFin i)]
  have hLt : (∫⁻ x, w i x ∂μ) < ∞ := calc
    _ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae (hOne i)
    _ < ∞ := by simp
  simpa only [ENNReal.toReal_ofReal ha] using ENNReal.toReal_mono hLt.ne (hLevel i)

end LeanPapers.DirectSums.Risk
