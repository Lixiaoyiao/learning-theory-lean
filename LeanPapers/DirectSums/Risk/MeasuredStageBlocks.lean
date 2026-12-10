import LeanPapers.DirectSums.Risk.IIDMeasuredReserveRounding

/-! Reindexing flat iid samples into finite families of independent blocks. -/

open MeasureTheory Set
open scoped Classical BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- Currying coordinates indexed by a dependent sum preserves the product law. -/
theorem measurePreserving_piCurry_const {I Z : Type*} [Fintype I] [MeasurableSpace Z]
    {K : I → Type*} [∀ i, Fintype (K i)] (D : Measure Z) [IsProbabilityMeasure D] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : I) (_ : K _) => Z))
      (Measure.pi (fun _ : Sigma K => D))
      (Measure.pi (fun i : I => Measure.pi fun _ : K i => D)) := by
  let e := MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => Z)
  refine ⟨e.measurable,?_⟩
  symm
  let C (i : I) := Set.pi (Set.univ : Set (K i)) '' Set.pi Set.univ (fun _ => {s : Set Z | MeasurableSet s})
  have hSpan (i : I) : (Measure.pi (fun _ : K i => D)).FiniteSpanningSetsIn (C i) :=
    Measure.FiniteSpanningSetsIn.pi (fun _ => D.toFiniteSpanningSetsIn)
  apply Measure.pi_eq_generateFrom (C := C) (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi) hSpan
  intro s hs
  have H (i : I) : ∃ T : K i → Set Z, (∀ j, MeasurableSet (T j)) ∧ s i = Set.univ.pi T := by
    obtain ⟨T,hT,he⟩ := hs i
    exact ⟨T,fun j => hT j (Set.mem_univ _),he.symm⟩
  choose T hT he using H
  have hPre : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun p : Sigma K => T p.1 p.2) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_univ_pi,he]
    exact ⟨fun h ⟨i,j⟩ => h i j,fun h i j => h ⟨i,j⟩⟩
  have hR : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi (fun i => he i ▸ MeasurableSet.univ_pi (hT i))
  rw [Measure.map_apply e.measurable hR,hPre,Measure.pi_pi]
  simp_rw [he,Measure.pi_pi]
  exact Fintype.prod_sigma _

/-- A fixed flattening equivalence, determined entirely by the stage lengths. -/
def flatStageBlocks {I Z : Type*} [Fintype I] [MeasurableSpace Z] (sizes : I → ℕ) :
    (Fin (∑ i, sizes i) → Z) ≃ᵐ ((i : I) → Fin (sizes i) → Z) := by
  let K := fun i => Fin (sizes i)
  have hc : Fintype.card (Sigma K) = ∑ i, sizes i := by simp [K]
  let k : Fin (∑ i, sizes i) ≃ Sigma K := (Fintype.equivFinOfCardEq hc).symm
  exact (MeasurableEquiv.piCongrLeft (fun _ : Sigma K => Z) k).trans
    (MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => Z))

/-- The same product law starting from a flat sample of the prescribed length. -/
theorem measurePreserving_flatStageBlocks {I Z : Type*} [Fintype I] [MeasurableSpace Z]
    (sizes : I → ℕ) (D : Measure Z) [IsProbabilityMeasure D] :
    MeasurePreserving (flatStageBlocks sizes) (Measure.pi (fun _ => D))
      (Measure.pi (fun i => Measure.pi fun _ : Fin (sizes i) => D)) := by
  let K := fun i => Fin (sizes i)
  unfold flatStageBlocks
  exact (measurePreserving_piCurry_const (K := K) D).comp
    (measurePreserving_piCongrLeft (fun _ : Sigma K => D) _)

/-- Independently sampled input and seed tapes can be paired stage by stage. -/
theorem measurePreserving_pairStageBlocks {I : Type*} [Fintype I] {X Y : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : (i : I) → Measure (X i)) (ν : (i : I) → Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun z : ((i : I) → X i) × ((i : I) → Y i) => fun i => (z.1 i,z.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi (fun i => (μ i).prod (ν i))) := by
  let f (z : ((i : I) → X i) × ((i : I) → Y i)) (i : I) := (z.1 i,z.2 i)
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hf,?_⟩
  symm
  let C (i : I) := image2 (· ×ˢ ·) {s : Set (X i) | MeasurableSet s} {s : Set (Y i) | MeasurableSet s}
  have hSpan (i : I) : ((μ i).prod (ν i)).FiniteSpanningSetsIn (C i) :=
    (μ i).toFiniteSpanningSetsIn.prod (ν i).toFiniteSpanningSetsIn
  apply Measure.pi_eq_generateFrom (C := C) (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod) hSpan
  intro s hs
  have H (i : I) : ∃ a : Set (X i), ∃ b : Set (Y i), MeasurableSet a ∧ MeasurableSet b ∧ s i = a ×ˢ b := by
    obtain ⟨a,ha,b,hb,he⟩ := hs i
    exact ⟨a,b,ha,hb,he.symm⟩
  choose a b ha hb he using H
  have hPre : f ⁻¹' Set.univ.pi s = (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,he,Set.mem_prod,f,forall_and]
  have hR : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi (fun i => he i ▸ (ha i).prod (hb i))
  change (Measure.map f ((Measure.pi μ).prod (Measure.pi ν))) (Set.univ.pi s) = _
  rw [Measure.map_apply hf hR,hPre,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi]
  simp_rw [he,Measure.prod_prod]
  rw [Finset.prod_mul_distrib]

end LeanPapers.DirectSums.Risk
