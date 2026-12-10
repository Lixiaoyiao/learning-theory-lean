import LeanPapers.DirectSums.Risk.FinitePriorFeasibility
import LeanPapers.DirectSums.Risk.PrefixMajorityRule

/-! Realizing the strict-majority bound on general countable-prefix paths. -/

open Set MeasureTheory
open scoped ENNReal Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {I X A Y : Type*} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- A fallback with zero success for each target yields a measurable deterministic
rule with error at most twice the finite-prior error, up to the threshold slack. -/
theorem exists_targetwise_majority_of_countable_prefix
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    (hPrefix : ∀ i : I, Countable (Iic i)) (fallback : A → X → Y)
    (hF : ∀ i, ∀ᵐ x ∂μ, fallback (train i x) x ≠ label i x)
    {a : ℝ} (ha : a < sInf (FinitePrior.finitePriorValues μ (fun x i => train i x) (fun x i => label i x))) :
    ∃ predict : A → X → Y, ∀ i,
      AEMeasurable (fun x => if predict (train i x) x = label i x then (1 : ℝ≥0∞) else 0) μ ∧
      (∫⁻ x, (if predict (train i x) x = label i x then (0 : ℝ≥0∞) else 1) ∂μ) ≤
        2*(1-ENNReal.ofReal a) := by
  have hFinite := finite_prior_threshold_feasible μ train label hT hL ha
  obtain ⟨w,hM,hOne,hLevel,hPath⟩ :=
    exists_targetwise_prefix_density μ train label hT hL hPrefix (fun _ => ENNReal.ofReal a) hFinite
  refine ⟨PrefixAllocation.transcriptMajority train label w fallback,fun i => ⟨?_,?_⟩⟩
  · exact PrefixAllocation.transcriptMajority_success_aemeasurable μ train label w fallback
      hPrefix hT hL hM i (hF i)
  · have hInterval : ∀ᵐ x ∂μ, ∃ j, label j x = label i x ∧
        PrefixAllocation.intervalLength
          (PrefixAllocation.firstWeight (fun k z => train k z = train i z) label w) j x = (w i x).toReal :=
      (hPath i).mono (fun _ ⟨j,_,hj,_,hlen⟩ => ⟨j,hj,hlen⟩)
    exact (PrefixAllocation.transcriptMajority_risk_le_two μ train label w fallback i
      (hM i).aemeasurable (hOne i) hInterval).trans
      (mul_le_mul_right (tsub_le_tsub_left (hLevel i) 1) 2)

end LeanPapers.DirectSums.Risk
