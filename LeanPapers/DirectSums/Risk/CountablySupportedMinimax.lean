import LeanPapers.DirectSums.Risk.CountablySupportedKernel
import LeanPapers.DirectSums.Risk.CountablySupportedFeasibility

/-! Targetwise minimax for countably supported training-and-test labels. -/

open Set MeasureTheory
open scoped ENNReal BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

open FinitePrior

set_option maxHeartbeats 1100000 in
/-- Every strict finite-prior threshold is attained by a prediction law.
Evaluation at each fixed label is also measurable along each target. -/
theorem exists_supported_rule_of_lt_finitePriors {I X A Y : Type*} [Nonempty I] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    (hTf : ∀ i a, MeasurableSet {x | train i x = a})
    (hLf : ∀ i b, MeasurableSet {x | label i x = b})
    (hSupport : ∀ i, HasCountableSupport μ (pairedPath train label i)) {a : ℝ}
    (ha : a < sInf (finitePriorValues μ (fun x i => train i x) (fun x i => label i x))) :
    ∃ K, Admissible μ (fun x i => train i x) (fun x i => label i x) K ∧
      (∀ i, a ≤ targetAccuracy μ (fun x i => train i x) (fun x i => label i x) K i) ∧
      ∀ i b, AEStronglyMeasurable (fun x => (K x (train i x)).real {b}) μ := by
  let path := pairedPath train label
  let hFiber := pairedPath_measurableFibers hTf hLf
  have hFinite := finite_prior_row_threshold_feasible μ train label hT hL hTf hLf ha
  obtain ⟨ν,hν,hScore⟩ := exists_rowMeasures_of_finite μ (cell path hFiber)
    (fun _ => ENNReal.ofReal a) hFinite
  let d := Classical.choice ‹Nonempty Y›
  let K := rowKernel μ ν d
  have hProb (x o) : IsProbabilityMeasure (K x o) := rowKernel_isProbability μ ν d x o
  have hMeas (i : I) : AEMeasurable (fun x => K x (train i x) {label i x}) μ := by
    exact aemeasurable_evaluate (hFiber i) (hSupport i)
      (fun p x => K x p.1 {p.2})
      (fun p => (measurable_rowKernel_singleton hν d p.1 p.2).aemeasurable)
  have hAdm : Admissible μ (fun x i => train i x) (fun x i => label i x) K :=
    ⟨hProb,fun i => (hMeas i).ennreal_toReal.aestronglyMeasurable⟩
  have hAcc (i : I) : a ≤ targetAccuracy μ (fun x i => train i x) (fun x i => label i x) K i := by
    let g (x : X) := K x (train i x) {label i x}
    have hCell (p : A × Y) : ν p (cell path hFiber i p).val ≤
        ∫⁻ x in (cell path hFiber i p).val, g x ∂μ := by
      refine (measure_le_rowKernel_setLIntegral hν d p.1 p.2 (cell path hFiber i p).property).trans_eq ?_
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (cell path hFiber i p).property] with x hx
      have he : (train i x,label i x) = p := hx
      rw [← he]
    have hB := score_le_lintegral_of_cells μ path hFiber (fun _ => ENNReal.ofReal a) ν i
      (hSupport i) (hScore i) g hCell
    have hInt : Integrable (fun x => (g x).toReal) μ :=
      integrable_unit_bounded (hAdm.2 i) (fun x => by
        letI := hProb x (train i x)
        exact ⟨measureReal_nonneg,measureReal_le_one⟩)
    have hEq : ENNReal.ofReal (targetAccuracy μ (fun x i => train i x) (fun x i => label i x) K i) =
        ∫⁻ x, g x ∂μ := by
      change ENNReal.ofReal (∫ x, (g x).toReal ∂μ) = _
      rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all μ (fun _ => ENNReal.toReal_nonneg))]
      apply lintegral_congr
      intro x
      letI := hProb x (train i x)
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [← hEq] at hB
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => measureReal_nonneg))).mp hB
  refine ⟨K,hAdm,hAcc,fun i b => ?_⟩
  exact (aemeasurable_evaluate (hFiber i) (hSupport i) (fun p x => K x p.1 {b})
    (fun p => (measurable_rowKernel_singleton hν d p.1 b).aemeasurable)).ennreal_toReal.aestronglyMeasurable

/-- The finite-prior minimax identity in the atomic-label model.
The targets and the ambient label space may have any cardinality. -/
theorem targetwiseMinimax_eq_finitePriors_of_supported_paths {I X A Y : Type*} [Nonempty I] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    (hTf : ∀ i a, MeasurableSet {x | train i x = a})
    (hLf : ∀ i b, MeasurableSet {x | label i x = b})
    (hSupport : ∀ i, HasCountableSupport μ (pairedPath train label i)) :
    targetwiseMinimaxAccuracy μ (fun x i => train i x) (fun x i => label i x) =
      sInf (finitePriorValues μ (fun x i => train i x) (fun x i => label i x)) := by
  apply le_antisymm (targetwiseMinimaxAccuracy_le_sInf_finitePriorValues μ hT hL)
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  obtain ⟨K,hAdm,hAcc,_⟩ := exists_supported_rule_of_lt_finitePriors μ train label hT hL hTf hLf hSupport ha'
  exact (not_le_of_gt ha) (le_csSup (achievable_bdd μ _ _) ⟨K,hAdm,hAcc⟩)

end LeanPapers.DirectSums.Risk.CountablySupported
