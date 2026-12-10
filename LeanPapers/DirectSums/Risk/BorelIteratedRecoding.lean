import LeanPapers.DirectSums.Risk.IteratedDeterministicTransport
import Mathlib.MeasureTheory.Measure.Dirac

/-! Test-first risk under measurable recoding of the input coordinates and labels. -/

open MeasureTheory

noncomputable section
namespace LeanPapers.DirectSums.Risk.FinitePrior

open CountablySupported

variable {I S X S' X' A A' Y Y' : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace S'] [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace Y']

private def recodeObs (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (b : A' ≃ A)
    (obs : S × X → I → A) : S' × X' → I → A' :=
  fun z t => b.symm (obs (eS z.1,eX z.2) t)

private def recodeLabel (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (eY : Y ≃ᵐ Y')
    (label : S × X → I → Y) : S' × X' → I → Y' :=
  fun z t => eY (label (eS z.1,eX z.2) t)

private def recodeKernel (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (b : A' ≃ A) (eY : Y ≃ᵐ Y')
    (K : S × X → A → Measure Y) : S' × X' → A' → Measure Y' :=
  fun z o => (K (eS z.1,eX z.2) (b o)).map eY

private theorem mapped_real_singleton (e : Y ≃ᵐ Y') (ν : Measure Y) (y : Y) :
    (ν.map e).real {e y} = ν.real {y} := by
  simp only [measureReal_def,MeasurableEquiv.map_apply]
  have he : e ⁻¹' {e y} = {y} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,e.injective.eq_iff]
  rw [he]

private theorem iteratedKernel_recode
    (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (b : A' ≃ A) (eY : Y ≃ᵐ Y')
    {μ : Measure S} {D : Measure X} {μ' : Measure S'} {D' : Measure X'}
    (hS : MeasurePreserving eS μ' μ) (hX : MeasurePreserving eX D' D)
    (obs : S × X → I → A) (label : S × X → I → Y) (K : S × X → A → Measure Y)
    (hK : IteratedAdmissible μ D obs label K) :
    let obs' := recodeObs eS eX b obs
    let lab' := recodeLabel eS eX eY label
    let K' := recodeKernel eS eX b eY K
    IteratedAdmissible μ' D' obs' lab' K' ∧
      ∀ t, iteratedAccuracy μ' D' obs' lab' K' t = iteratedAccuracy μ D obs label K t := by
  let f (t : I) (s : S) (x : X) := (K (s,x) (obs (s,x) t)).real {label (s,x) t}
  let g (t : I) (s : S') (x : X') :=
    (recodeKernel eS eX b eY K (s,x) (recodeObs eS eX b obs (s,x) t)).real
      {recodeLabel eS eX eY label (s,x) t}
  have hg (t : I) (s : S') : g t s = fun x => f t (eS s) (eX x) := by
    funext x
    simp only [g,f,recodeKernel,recodeObs,recodeLabel,b.apply_symm_apply,mapped_real_singleton]
  have hInner (t : I) (s : S') : (∫ x, g t s x ∂D') = ∫ x, f t (eS s) x ∂D := by
    rw [hg]
    exact hX.integral_comp' (f t (eS s))
  refine ⟨⟨?_,fun t => ⟨?_,?_⟩⟩,fun t => ?_⟩
  · intro z o
    letI := hK.1 (eS z.1,eX z.2) (b o)
    exact Measure.isProbabilityMeasure_map eY.measurable.aemeasurable
  · change ∀ᵐ s ∂μ', AEStronglyMeasurable (g t s) D'
    filter_upwards [hS.quasiMeasurePreserving.ae (hK.2 t).1] with s hs
    rw [hg]
    exact hs.comp_quasiMeasurePreserving hX.quasiMeasurePreserving
  · change AEStronglyMeasurable (fun s => ∫ x, g t s x ∂D') μ'
    simp_rw [hInner]
    exact (hK.2 t).2.comp_quasiMeasurePreserving hS.quasiMeasurePreserving
  · change (∫ s, ∫ x, g t s x ∂D' ∂μ') = ∫ s, ∫ x, f t s x ∂D ∂μ
    simp_rw [hInner]
    exact hS.integral_comp' (fun s => ∫ x, f t s x ∂D)

private theorem iteratedAchievable_recode_subset
    (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (b : A' ≃ A) (eY : Y ≃ᵐ Y')
    {μ : Measure S} {D : Measure X} {μ' : Measure S'} {D' : Measure X'}
    (hS : MeasurePreserving eS μ' μ) (hX : MeasurePreserving eX D' D)
    (obs : S × X → I → A) (label : S × X → I → Y) :
    iteratedAchievable μ D obs label ⊆ iteratedAchievable μ' D' (recodeObs eS eX b obs)
      (recodeLabel eS eX eY label) := by
  rintro a ⟨K,hK,hA⟩
  obtain ⟨hK',hSame⟩ := iteratedKernel_recode eS eX b eY hS hX obs label K hK
  exact ⟨recodeKernel eS eX b eY K,hK',fun t => (hA t).trans_eq (hSame t).symm⟩

private theorem deterministicIteratedAchievable_recode_subset
    (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (b : A' ≃ A) (eY : Y ≃ᵐ Y')
    {μ : Measure S} {D : Measure X} {μ' : Measure S'} {D' : Measure X'}
    (hS : MeasurePreserving eS μ' μ) (hX : MeasurePreserving eX D' D)
    (obs : S × X → I → A) (label : S × X → I → Y) :
    deterministicIteratedAchievable μ D obs label ⊆ deterministicIteratedAchievable μ' D' (recodeObs eS eX b obs)
      (recodeLabel eS eX eY label) := by
  rintro a ⟨d,hD,hA⟩
  let d' (z : S' × X') (o : A') := eY (d (eS z.1,eX z.2) (b o))
  have hEq : recodeKernel eS eX b eY (diracRule d) = diracRule d' := by
    funext z o
    exact Measure.map_dirac' eY.measurable (d (eS z.1,eX z.2) (b o))
  obtain ⟨hK',hSame⟩ := iteratedKernel_recode eS eX b eY hS hX obs label (diracRule d) hD
  rw [hEq] at hK' hSame
  exact ⟨d',hK',fun t => (hA t).trans_eq (hSame t).symm⟩

/-- Measurable recoding preserves the deterministic and randomized risks
with target-dependent completions and test-first integration. -/
theorem iteratedRiskPair_recode
    (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (b : A' ≃ A) (eY : Y ≃ᵐ Y')
    {μ : Measure S} {D : Measure X} {μ' : Measure S'} {D' : Measure X'}
    (hS : MeasurePreserving eS μ' μ) (hX : MeasurePreserving eX D' D)
    (obs : S × X → I → A) (label : S × X → I → Y) :
    let obs' (z : S' × X') (t : I) := b.symm (obs (eS z.1,eX z.2) t)
    let label' (z : S' × X') (t : I) := eY (label (eS z.1,eX z.2) t)
    deterministicIteratedRisk μ' D' obs' label' = deterministicIteratedRisk μ D obs label ∧
      iteratedMinimaxRisk μ' D' obs' label' = iteratedMinimaxRisk μ D obs label := by
  have hObs : recodeObs eS.symm eX.symm b.symm (recodeObs eS eX b obs) = obs := by
    funext z t
    simp only [recodeObs,MeasurableEquiv.apply_symm_apply,Equiv.symm_symm,Equiv.apply_symm_apply,Prod.eta]
  have hLabel : recodeLabel eS.symm eX.symm eY.symm (recodeLabel eS eX eY label) = label := by
    funext z t
    simp only [recodeLabel,MeasurableEquiv.apply_symm_apply,MeasurableEquiv.symm_apply_apply,Prod.eta]
  constructor
  · unfold deterministicIteratedRisk
    congr 2
    apply Set.Subset.antisymm _ (deterministicIteratedAchievable_recode_subset eS eX b eY hS hX obs label)
    have hReverse := deterministicIteratedAchievable_recode_subset eS.symm eX.symm b.symm eY.symm hS.symm hX.symm
      (recodeObs eS eX b obs) (recodeLabel eS eX eY label)
    rw [hObs,hLabel] at hReverse
    exact hReverse
  · unfold iteratedMinimaxRisk iteratedMinimaxAccuracy
    congr 2
    apply Set.Subset.antisymm _ (iteratedAchievable_recode_subset eS eX b eY hS hX obs label)
    have hReverse := iteratedAchievable_recode_subset eS.symm eX.symm b.symm eY.symm hS.symm hX.symm
      (recodeObs eS eX b obs) (recodeLabel eS eX eY label)
    rw [hObs,hLabel] at hReverse
    exact hReverse

end LeanPapers.DirectSums.Risk.FinitePrior
