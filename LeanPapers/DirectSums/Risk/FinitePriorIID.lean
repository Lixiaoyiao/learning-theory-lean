import LeanPapers.DirectSums.Risk.FinitePriorTensorization

/-! Iid paths for the fixed-marginal finite-prior theorem. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.FinitePrior

private def flattenPaths {I J X : Type*} [MeasurableSpace X] :
    (I → J → X) ≃ᵐ (I × J → X) where
  toFun f p := f p.1 p.2
  invFun f i j := f (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr (fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  measurable_invFun := measurable_pi_iff.mpr (fun i =>
    measurable_pi_iff.mpr (fun j => measurable_pi_apply (i,j)))

private theorem flattenPaths_preserving {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (flattenPaths (I := I) (J := J) (X := X))
      (Measure.pi (fun _ : I => Measure.pi (fun _ : J => μ)))
      (Measure.pi (fun _ : I×J => μ)) := by
  refine ⟨flattenPaths.measurable,(Measure.pi_eq (fun s _ => ?_)).symm⟩
  rw [MeasurableEquiv.map_apply]
  have he : (flattenPaths (I := I) (J := J) (X := X)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s (i,j))) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Prod.forall]
    rfl
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

/-- The iid sample of product observations is the independent product of
the individual iid paths after transposing their finite coordinates. -/
theorem measurePreserving_transpose_iid {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (s : I → J → X) j i => s i j)
      (Measure.pi (fun _ : I => Measure.pi (fun _ : J => μ)))
      (Measure.pi (fun _ : J => Measure.pi (fun _ : I => μ))) := by
  let hF := flattenPaths_preserving (I := I) (J := J) μ
  let hG := flattenPaths_preserving (I := J) (J := I) μ
  let hSwap := measurePreserving_piCongrLeft (fun _ : J×I => μ) (Equiv.prodComm I J)
  exact hG.symm.comp (hSwap.comp hF)

section Training

variable {Θ X Y : Type*} [MeasurableSpace X]

abbrev trainingPath {n : ℕ} (h : Θ → X → Y) (z : Fin (n+1) → X) (t : Θ) : Fin n → Y :=
  fun j => h t (z j.succ)

abbrev testPath {n : ℕ} (h : Θ → X → Y) (z : Fin (n+1) → X) (t : Θ) : Y :=
  h t (z 0)

theorem iid_measurable_agreement {n : ℕ} (h : Θ → X → Y)
    (he : ∀ t u, MeasurableSet {x | h t x = h u x}) :
    MeasurableAgreement (@trainingPath Θ X Y n h) ∧
      MeasurableAgreement (@testPath Θ X Y n h) := by
  constructor
  · intro t u
    change MeasurableSet {s : Fin (n+1) → X | trainingPath h s t = trainingPath h s u}
    rw [show {s : Fin (n+1) → X | trainingPath h s t = trainingPath h s u} =
        ⋂ j : Fin n, (fun s : Fin (n+1) → X => s j.succ) ⁻¹' {x | h t x = h u x} from by
      ext s
      simp [trainingPath,funext_iff]]
    exact MeasurableSet.iInter (fun j => (he t u).preimage (measurable_pi_apply j.succ))
  · intro t u
    exact (he t u).preimage (measurable_pi_apply (0 : Fin (n+1)))

end Training
end LeanPapers.DirectSums.Risk.FinitePrior
