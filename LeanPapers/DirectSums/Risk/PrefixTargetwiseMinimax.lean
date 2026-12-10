import LeanPapers.DirectSums.Risk.PrefixSuccessAccuracy
import LeanPapers.DirectSums.Risk.PrefixAllocationMeasure
import LeanPapers.DirectSums.Risk.FinitePriorFeasibility

/-! Implementing the compact success weights on countable target prefixes. -/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {I X A Y : Type*} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- When every target has countably many predecessors, a singleton-free
probability law absorbs the residual mass without affecting target accuracy. -/
theorem targetwiseMinimaxAccuracy_eq_finitePriors_of_countable_prefix
    (μ : Measure X) [IsProbabilityMeasure μ] (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    (h₀ : ∀ y, μ₀ {y} = 0) (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    (hPrefix : ∀ i : I, Countable (Iic i)) :
    FinitePrior.targetwiseMinimaxAccuracy μ (fun x i => train i x) (fun x i => label i x) =
      sInf (FinitePrior.finitePriorValues μ (fun x i => train i x) (fun x i => label i x)) := by
  apply le_antisymm (FinitePrior.targetwiseMinimaxAccuracy_le_sInf_finitePriorValues μ hT hL)
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  have ha₀ : 0 ≤ a := by
    have hMem := FinitePrior.zero_achievable μ (fun x i => train i x) hL
    exact ((le_csSup (FinitePrior.achievable_bdd μ _ _) hMem).trans ha.le)
  have hFinite := finite_prior_threshold_feasible μ train label hT hL ha'
  obtain ⟨w,hM,hOne,hLevel,hPath⟩ :=
    exists_targetwise_prefix_density μ train label hT hL hPrefix (fun _ => ENNReal.ofReal a) hFinite
  let K (x : X) (o : A) := PrefixAllocation.allocationMeasure μ₀
    (PrefixAllocation.firstWeight (fun k z => train k z = o) label w) label x
  have hScore (i : I) : (fun x => K x (train i x) {label i x}) =ᵐ[μ] w i := by
    filter_upwards [hPath i,hOne i] with x hx hWi
    obtain ⟨j,_,hJ,hFirst,hLength⟩ := hx
    let w' := PrefixAllocation.firstWeight (fun k z => train k z = train i x) label w
    have hFirst' : PrefixAllocation.firstLabel (fun k z => train k z = train i x) label j x := hFirst
    have hMass := PrefixAllocation.allocationMeasure_singleton_of_first μ₀ h₀ w hFirst'
    change (PrefixAllocation.allocationMeasure μ₀ w' label x) {label i x} = w i x
    rw [← hJ,hMass]
    have hW' : PrefixAllocation.clippedWeight w' j x ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top <| calc
        PrefixAllocation.clippedWeight w' j x ≤ min 1 (PrefixAllocation.stop w' j x) := tsub_le_self
        _ ≤ 1 := min_le_left _ _
    apply (ENNReal.toReal_eq_toReal_iff' hW' (ne_top_of_le_ne_top ENNReal.one_ne_top hWi)).mp
    rw [PrefixAllocation.clippedWeight_toReal]
    exact hLength
  have hA := achievable_of_realized_scores μ train label K w ha₀ hM hOne hLevel
    (fun x o => PrefixAllocation.allocationMeasure_isProbability μ₀ _ _ x) hScore
  exact (not_le_of_gt ha) (le_csSup (FinitePrior.achievable_bdd μ _ _) hA)

end LeanPapers.DirectSums.Risk
