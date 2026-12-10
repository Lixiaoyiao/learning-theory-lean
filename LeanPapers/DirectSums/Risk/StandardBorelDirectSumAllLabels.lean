import LeanPapers.DirectSums.Risk.CountableLabelMajority
import LeanPapers.DirectSums.Risk.StandardBorelIteratedCH

/-! The CH deterministic risk comparison in the completed common-path model,
including both countable and uncountable standard Borel labels. -/

open Set MeasureTheory
open scoped Cardinal Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

open FinitePrior

theorem iid_row_deterministic_directSum_countable_labels {I X Y : Type*}
    [Nonempty I] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    (h : I → X → Y) (hM : ∀ i, Measurable (h i)) (default : Y)
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let μᵣ := Measure.pi (fun _ : Fin (n+1) => Measure.pi (fun _ : Fin r => D))
    let e := deterministicTargetwiseRisk μ (trainingPath h) (testPath h)
    let eᵣ := deterministicTargetwiseRisk μᵣ (trainingPath (productConcept r h)) (testPath (productConcept r h))
    (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ eᵣ ∧ eᵣ ≤ min 1 ((r:ℝ)*e) := by
  letI : Nonempty Y := ⟨default⟩
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  obtain ⟨hO,hL⟩ := iid_measurable_agreement (n := n) h (fun i j => measurableSet_eq_fun (hM i) (hM j))
  have hPrior := (CountablySupported.iid_targetwiseMinimax_of_countably_supported_labels D n h hM
    (fun _ => ⟨univ,Set.to_countable _,ae_of_all _ (fun _ => mem_univ _)⟩)).1
  have hOne : targetwiseMinimaxAccuracy μ (trainingPath h) (testPath h) ≤ 1 := by
    apply csSup_le ⟨0,zero_achievable μ _ hL⟩
    rintro a ⟨K,hK,hA⟩
    let t : I := Classical.choice inferInstance
    exact (hA t).trans (targetAccuracy_le_one μ hK t)
  have hRound : deterministicTargetwiseRisk μ (trainingPath h) (testPath h) ≤
      2*targetwiseMinimaxRisk μ (trainingPath h) (testPath h) := by
    apply deterministicTargetwiseRisk_le_twice_of_rounding μ _ hL
    intro a ha hAv
    obtain ⟨d,hD⟩ := iid_exists_targetwise_majority_countable_labels D n h hM default (hAv.trans_eq hPrior)
    exact deterministicAchievable_of_error_bound μ _ _ (fun z o => d o z)
      ha (hAv.le.trans hOne) (fun i => (hD i).1) (fun i => (hD i).2)
  dsimp only
  rw [iid_product_deterministicTargetwiseRisk_eq]
  exact deterministicTargetwiseRisk_directSum r μ hO hL hPrior hRound

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

/-- At CH, the deterministic iid direct-sum comparison holds for arbitrary
standard Borel label spaces under completed pathwise measurability. -/
theorem iid_row_deterministic_directSum_of_CH
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)] [Nonempty Y]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁)
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ) :
    let h (f : BorelConcept H) := f.val.val
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let μᵣ := Measure.pi (fun _ : Fin (n+1) => Measure.pi (fun _ : Fin r => D))
    let e := deterministicTargetwiseRisk μ (trainingPath h) (testPath h)
    let eᵣ := deterministicTargetwiseRisk μᵣ (trainingPath (productConcept r h)) (testPath (productConcept r h))
    (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ eᵣ ∧ eᵣ ≤ min 1 ((r:ℝ)*e) := by
  by_cases hY : Countable Y
  · letI := hY
    exact iid_row_deterministic_directSum_countable_labels (fun f : BorelConcept H => f.val.val)
      (fun f => f.val.property) (Classical.choice ‹Nonempty Y›) D n r
  · exact iid_row_deterministic_directSum_of_CH_uncountable_labels (H := H) hCH hY D n r

end LeanPapers.DirectSums.Risk
