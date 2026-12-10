import LeanPapers.DirectSums.Risk.IteratedDeterministicProduct
import LeanPapers.DirectSums.Risk.TargetwiseRiskTransport

/-! Reindex training and test inputs separately in a deterministic iterated experiment. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.FinitePrior

open CountablySupported

variable {I S X S' X' A A' Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace S'] [MeasurableSpace X'] [MeasurableSpace Y]

private theorem deterministicIteratedAchievable_reindex_one_way
    (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (b : A' ≃ A)
    {μ : Measure S} {D : Measure X} {μ' : Measure S'} {D' : Measure X'}
    (hS : MeasurePreserving eS μ' μ) (hX : MeasurePreserving eX D' D)
    (obs : S × X → I → A) (label : S × X → I → Y) :
    deterministicIteratedAchievable μ D obs label ⊆ deterministicIteratedAchievable μ' D'
      (fun z t => b.symm (obs (eS z.1,eX z.2) t)) (fun z t => label (eS z.1,eX z.2) t) := by
  rintro a ⟨d,hK,hAcc⟩
  let d' (z : S' × X') (o : A') := d (eS z.1,eX z.2) (b o)
  let f (t : I) (s : S) (x : X) := (diracRule d (s,x) (obs (s,x) t)).real {label (s,x) t}
  let g (t : I) (s : S') (x : X') := (diracRule d' (s,x)
    (b.symm (obs (eS s,eX x) t))).real {label (eS s,eX x) t}
  have hg (t : I) (s : S') : g t s = fun x => f t (eS s) (eX x) := by
    funext x
    simp only [g,f,d',diracRule,b.apply_symm_apply]
  have hInner (t : I) (s : S') : (∫ x, g t s x ∂D') = ∫ x, f t (eS s) x ∂D := by
    rw [hg]
    exact hX.integral_comp' (f t (eS s))
  refine ⟨d',⟨fun _ _ => inferInstance,fun t => ⟨?_,?_⟩⟩,fun t => (hAcc t).trans_eq ?_⟩
  · change ∀ᵐ s ∂μ', AEStronglyMeasurable (g t s) D'
    filter_upwards [hS.quasiMeasurePreserving.ae (hK.2 t).1] with s hs
    rw [hg]
    exact hs.comp_quasiMeasurePreserving hX.quasiMeasurePreserving
  · change AEStronglyMeasurable (fun s => ∫ x, g t s x ∂D') μ'
    simp_rw [hInner]
    exact (hK.2 t).2.comp_quasiMeasurePreserving hS.quasiMeasurePreserving
  · change (∫ s, ∫ x, f t s x ∂D ∂μ) = ∫ s, ∫ x, g t s x ∂D' ∂μ'
    simp_rw [hInner]
    exact (hS.integral_comp' (fun s => ∫ x, f t s x ∂D)).symm

/-- Separate measure-preserving coordinate changes and a transcript bijection
preserve the deterministic minimax risk under iterated integration. -/
theorem deterministicIteratedRisk_reindex
    (eS : S' ≃ᵐ S) (eX : X' ≃ᵐ X) (b : A' ≃ A)
    {μ : Measure S} {D : Measure X} {μ' : Measure S'} {D' : Measure X'}
    (hS : MeasurePreserving eS μ' μ) (hX : MeasurePreserving eX D' D)
    (obs : S × X → I → A) (label : S × X → I → Y) :
    deterministicIteratedRisk μ' D' (fun z t => b.symm (obs (eS z.1,eX z.2) t))
      (fun z t => label (eS z.1,eX z.2) t) = deterministicIteratedRisk μ D obs label := by
  unfold deterministicIteratedRisk
  congr 2
  apply Set.Subset.antisymm _ (deterministicIteratedAchievable_reindex_one_way eS eX b hS hX obs label)
  simpa only [MeasurableEquiv.apply_symm_apply,Equiv.symm_symm,Equiv.apply_symm_apply,Prod.eta] using
    deterministicIteratedAchievable_reindex_one_way eS.symm eX.symm b.symm hS.symm hX.symm
      (fun z t => b.symm (obs (eS z.1,eX z.2) t)) (fun z t => label (eS z.1,eX z.2) t)

end LeanPapers.DirectSums.Risk.FinitePrior
