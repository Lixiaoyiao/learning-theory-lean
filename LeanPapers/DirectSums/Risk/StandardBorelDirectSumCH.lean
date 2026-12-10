import LeanPapers.DirectSums.Risk.StandardBorelMixedMajority
import LeanPapers.DirectSums.Risk.DeterministicDirectSumComparison

/-! The deterministic CH implication for uncountable standard Borel labels. -/

open Set MeasureTheory
open scoped Cardinal Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

theorem iid_deterministicTargetwiseRisk_le_twice_of_CH_uncountable_labels
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) (hY : ¬ Countable Y)
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let h (f : BorelConcept H) := f.val.val
    FinitePrior.deterministicTargetwiseRisk μ (FinitePrior.trainingPath h) (FinitePrior.testPath h) ≤
      2 * FinitePrior.targetwiseMinimaxRisk μ (FinitePrior.trainingPath h) (FinitePrior.testPath h) := by
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  let h (f : BorelConcept H) := f.val.val
  let obs := FinitePrior.trainingPath (n := n) h
  let label := FinitePrior.testPath (n := n) h
  have hEq := FinitePrior.iid_measurable_agreement (n := n) h measurableSet_borelConcept_eq
  have hPrior := iid_targetwiseMinimax_of_CH_uncountable_labels (H := H) hCH hY D n
  have hOne : FinitePrior.targetwiseMinimaxAccuracy μ obs label ≤ 1 := by
    apply csSup_le ⟨0,FinitePrior.zero_achievable μ obs hEq.2⟩
    rintro a ⟨K,hK,hA⟩
    let t : BorelConcept H := Classical.choice inferInstance
    exact (hA t).trans (FinitePrior.targetAccuracy_le_one μ hK t)
  apply FinitePrior.deterministicTargetwiseRisk_le_twice_of_rounding μ obs hEq.2
  intro a ha ha'
  obtain ⟨d,hD⟩ := iid_exists_targetwise_majority_of_CH_mixed (H := H) hCH hY D n
    (ha'.trans_eq hPrior)
  exact FinitePrior.deterministicAchievable_of_error_bound μ obs label (fun z o => d o z)
    ha (ha'.le.trans hOne) (fun i => (hD i).1) (fun i => (hD i).2)

/-- A.4's two-sided deterministic risk comparison, on the product of iid
paths, for arbitrary iid input laws including mixed and atomic marginals. -/
theorem iid_deterministicTargetwiseRisk_directSum_of_CH_uncountable_labels
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) (hY : ¬ Countable Y)
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let h (f : BorelConcept H) := f.val.val
    let obs := FinitePrior.trainingPath (n := n) h
    let label := FinitePrior.testPath (n := n) h
    let e := FinitePrior.deterministicTargetwiseRisk μ obs label
    let eᵣ := FinitePrior.deterministicTargetwiseRisk (Measure.pi (fun _ : Fin r => μ))
      (FinitePrior.productPath r obs) (FinitePrior.productPath r label)
    (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ eᵣ ∧ eᵣ ≤ min 1 ((r:ℝ)*e) := by
  let h (f : BorelConcept H) := f.val.val
  obtain ⟨hO,hL⟩ := FinitePrior.iid_measurable_agreement (n := n) h measurableSet_borelConcept_eq
  exact FinitePrior.deterministicTargetwiseRisk_directSum r (Measure.pi (fun _ : Fin (n+1) => D)) hO hL
    (iid_targetwiseMinimax_of_CH_uncountable_labels (H := H) hCH hY D n)
    (iid_deterministicTargetwiseRisk_le_twice_of_CH_uncountable_labels (H := H) hCH hY D n)

end LeanPapers.DirectSums.Risk
