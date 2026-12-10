import LeanPapers.DirectSums.Risk.StandardBorelRandomizedCH
import LeanPapers.DirectSums.Risk.PrefixTargetwiseMajority
import LeanPapers.DirectSums.Risk.PrefixDiffuseFallback

/-! Deterministic rounding for a diffuse iid marginal under CH. -/

open Set MeasureTheory
open scoped Cardinal ENNReal Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

/-- With at least one training observation from a nonatomic marginal, the
first training input supplies a zero-success fallback for majority rounding. -/
theorem iid_exists_targetwise_majority_of_CH_diffuse
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) (hY : ¬ Countable Y)
    (D : Measure X) [IsProbabilityMeasure D] [NoAtoms D] (n : ℕ) {a : ℝ}
    (ha : let μ := Measure.pi (fun _ : Fin (n+2) => D)
          let h (f : BorelConcept H) := f.val.val
          a < sInf (FinitePrior.finitePriorValues μ (FinitePrior.trainingPath h) (FinitePrior.testPath h))) :
    let μ := Measure.pi (fun _ : Fin (n+2) => D)
    let h (f : BorelConcept H) := f.val.val
    ∃ predict : (Fin (n+1) → Y) → (Fin (n+2) → X) → Y, ∀ f : BorelConcept H,
      AEMeasurable (fun z => if predict (FinitePrior.trainingPath h z f) z = h f (z 0)
        then (1 : ℝ≥0∞) else 0) μ ∧
      (∫⁻ z, (if predict (FinitePrior.trainingPath h z f) z = h f (z 0)
        then (0 : ℝ≥0∞) else 1) ∂μ) ≤ 2*(1-ENNReal.ofReal a) := by
  refine borelConcept_with_countable_prefix_of_CH (H := H) hCH (fun hPref => ?_)
  let b := measurableEmbedding_embeddingReal Y
  letI : MeasurableEq Y := ⟨by
    change MeasurableSet {z : Y × Y | z.1 = z.2}
    simpa only [Function.comp_apply,b.injective.eq_iff] using measurableSet_eq_fun
      (b.measurable.comp measurable_fst) (b.measurable.comp measurable_snd)⟩
  obtain ⟨e,hE,hInj⟩ := PrefixAllocation.exists_measurable_injection_into_uncountable (X := X) hY
  let h (f : BorelConcept H) := f.val.val
  obtain ⟨hT,hL⟩ := FinitePrior.iid_measurable_agreement (n := n+1) h
    (fun f g => measurableSet_eq_fun f.val.property g.val.property)
  exact exists_targetwise_majority_of_countable_prefix (Measure.pi (fun _ : Fin (n+2) => D))
    (fun f z => FinitePrior.trainingPath h z f) (fun f z => h f (z 0)) hT hL hPref
    (fun _ z => e (z (Fin.succ (0 : Fin (n+1)))))
    (fun f => PrefixAllocation.firstTrainingInput_wrong_ae_of_noAtoms D hE hInj f.val.property 0) ha

end LeanPapers.DirectSums.Risk
