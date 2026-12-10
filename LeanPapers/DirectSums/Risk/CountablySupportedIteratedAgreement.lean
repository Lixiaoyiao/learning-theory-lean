import LeanPapers.DirectSums.Risk.CountablySupportedIteratedIID

/-! Transport the finite-prior identity to the training-and-test split
and compare the two measurability conventions under measurable agreement. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

open FinitePrior

theorem finitePriorValues_pullback {I Z W O Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure Z} {ν : Measure W}
    (e : W ≃ᵐ Z) (he : MeasurePreserving e ν μ) (obs : Z → I → O) (label : Z → I → Y) :
    finitePriorValues ν (fun z i => obs (e z) i) (fun z i => label (e z) i) =
      finitePriorValues μ obs label := by
  have hInt (m : ℕ) (t : Fin (m+1) → I) (π : Law (Fin (m+1))) :
      (∫ z, value π (fun z j => obs (e z) (t j)) (fun z j => label (e z) (t j)) z ∂ν) =
        ∫ z, value π (fun z j => obs z (t j)) (fun z j => label z (t j)) z ∂μ :=
    he.integral_comp' (value π (fun z j => obs z (t j)) (fun z j => label z (t j)))
  ext a
  simp only [finitePriorValues,Set.mem_setOf_eq,hInt]

/-- Measurable pairwise agreements and a finite-prior identity for iid
paths suffice to recover the same minimax risk under test-first integration. -/
theorem iid_iteratedMinimaxRisk_eq_path_of_agreement
    {I X Y : Type*} [Nonempty I] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) (h : I → X → Y)
    (hEq : ∀ t u, MeasurableSet {x | h t x = h u x})
    (hIdentity : targetwiseMinimaxAccuracy (Measure.pi (fun _ : Fin (n+1) => D))
      (trainingPath h) (testPath h) = sInf (finitePriorValues
        (Measure.pi (fun _ : Fin (n+1) => D)) (trainingPath h) (testPath h))) :
    iteratedMinimaxRisk (Measure.pi (fun _ : Fin n => D)) D (splitTraining h) (splitTest h) =
      targetwiseMinimaxRisk (Measure.pi (fun _ : Fin (n+1) => D)) (trainingPath h) (testPath h) := by
  let σ := Measure.pi (fun _ : Fin n => D)
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  let ν := σ.prod D
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
  let e : ((Fin n → X) × X) ≃ᵐ (Fin (n+1) → X) := (e₀.trans MeasurableEquiv.prodComm).symm
  have h₀ : MeasurePreserving e₀ μ (D.prod σ) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => D) 0
  have hSwap : MeasurePreserving (Prod.swap : X × (Fin n → X) → (Fin n → X) × X)
      (D.prod σ) ν := Measure.measurePreserving_swap
  have hE : MeasurePreserving e ν μ := (hSwap.comp h₀).symm
  have ht : (fun z t => trainingPath h (e z) t) = splitTraining h := by
    funext z t j
    change h t (Fin.insertNth (α := fun _ : Fin (n+1) => X) 0 z.2 z.1 j.succ) = h t (z.1 j)
    rw [Fin.insertNth_zero',Fin.cons_succ]
  have hp : (fun z t => testPath h (e z) t) = splitTest h := by
    funext z t
    change h t (Fin.insertNth (α := fun _ : Fin (n+1) => X) 0 z.2 z.1 0) = h t z.2
    rw [Fin.insertNth_apply_same]
  obtain ⟨hT,hL⟩ := iid_measurable_agreement (n := n) h hEq
  have hSplit : MeasurableAgreement (splitTraining (n := n) h) ∧
      MeasurableAgreement (splitTest (n := n) h) := by
    rw [← ht,← hp]
    exact ⟨fun t u => (hT t u).preimage e.measurable,fun t u => (hL t u).preimage e.measurable⟩
  have hRisk : targetwiseMinimaxRisk ν (splitTraining h) (splitTest h) =
      targetwiseMinimaxRisk μ (trainingPath h) (testPath h) := by
    simpa only [Equiv.refl_symm,Equiv.refl_apply,ht,hp] using
      targetwiseMinimaxRisk_reindex e (Equiv.refl (Fin n → Y)) hE (trainingPath h) (testPath h)
  have hAcc : targetwiseMinimaxAccuracy ν (splitTraining h) (splitTest h) =
      targetwiseMinimaxAccuracy μ (trainingPath h) (testPath h) := by
    unfold targetwiseMinimaxRisk at hRisk
    linarith only [hRisk]
  have hValues : finitePriorValues ν (splitTraining h) (splitTest h) =
      finitePriorValues μ (trainingPath h) (testPath h) := by
    simpa only [ht,hp] using finitePriorValues_pullback e hE (trainingPath h) (testPath h)
  have hIdentity' := hAcc.trans (hIdentity.trans (congrArg sInf hValues).symm)
  exact (iteratedMinimaxRisk_eq_targetwise_of_agreement σ D hSplit.1 hSplit.2 hIdentity').trans hRisk

end LeanPapers.DirectSums.Risk.CountablySupported
