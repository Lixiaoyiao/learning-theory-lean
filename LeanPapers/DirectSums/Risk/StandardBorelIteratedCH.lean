import LeanPapers.DirectSums.Risk.CountablySupportedIteratedAgreement

/-! Single-task test-first integration in the uncountable-label CH argument. -/

open Set MeasureTheory
open scoped Cardinal

noncomputable section

namespace LeanPapers.DirectSums.Risk

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

/-- The uncountable-label CH randomized minimax value is unchanged when the
learner is required to be measurable only for the two successive integrals. -/
theorem iid_iteratedMinimaxRisk_eq_path_of_CH_uncountable_labels
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) (hY : ¬ Countable Y)
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) :
    let h (f : BorelConcept H) := f.val.val
    CountablySupported.iteratedMinimaxRisk (Measure.pi (fun _ : Fin n => D)) D
      (CountablySupported.splitTraining h) (CountablySupported.splitTest h) =
      FinitePrior.targetwiseMinimaxRisk (Measure.pi (fun _ : Fin (n+1) => D))
        (FinitePrior.trainingPath h) (FinitePrior.testPath h) := by
  let h (f : BorelConcept H) := f.val.val
  exact CountablySupported.iid_iteratedMinimaxRisk_eq_path_of_agreement D n h
    measurableSet_borelConcept_eq (iid_targetwiseMinimax_of_CH_uncountable_labels (H := H) hCH hY D n)

end LeanPapers.DirectSums.Risk
