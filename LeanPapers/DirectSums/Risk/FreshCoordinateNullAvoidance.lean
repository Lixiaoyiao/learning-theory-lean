import Mathlib.Probability.Independence.InfinitePi

/-! Fresh coordinates avoid parameterized null sections in the infinite product measure. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory ProbabilityTheory
open scoped Classical

variable {I : Type*} {X : I → Type*} [mX : ∀ i, MeasurableSpace (X i)]

/-- A coordinate outside a subproduct remains independent of the whole subproduct. -/
theorem measurePreserving_restrict_with_fresh_coordinate
    (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Set I) (j : I) (hj : j ∉ S) :
    MeasurePreserving (fun ω : (∀ i, X i) => (S.restrict ω, ω j))
      (Measure.infinitePi μ) ((Measure.infinitePi fun i : S => μ i).prod (μ j)) := by
  let M (i : I) := (mX i).comap (Function.eval i)
  have hInd : iIndep M (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun i => (id : X i → X i)) (fun _ => measurable_id)
  have hLe (i : I) : M i ≤ (inferInstance : MeasurableSpace ((i : I) → X i)) :=
    (measurable_iff_comap_le.mp (measurable_pi_apply i))
  have hDisj : Disjoint S ({j} : Set I) := Set.disjoint_left.mpr (by
    intro i hi hij
    rw [mem_singleton_iff.mp hij] at hi
    exact hj hi)
  have hD := indep_iSup_of_disjoint hLe hInd hDisj
  have hL : (inferInstance : MeasurableSpace ((i : S) → X i)).comap S.restrict ≤ ⨆ i ∈ S, M i := by
    simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    refine iSup_le fun i : S => ?_
    change M i.val ≤ ⨆ i ∈ S, M i
    exact le_iSup_of_le i.val (le_iSup (fun _ : i.val ∈ S => M i.val) i.property)
  have hR : M j ≤ ⨆ i ∈ ({j} : Set I), M i :=
    le_iSup_of_le j (le_iSup (fun _ : j ∈ ({j} : Set I) => M j) (mem_singleton j))
  have hF : IndepFun (S.restrict : ((i : I) → X i) → ((i : S) → X i)) (Function.eval j)
      (Measure.infinitePi μ) :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hD hL) hR
  have hS : Measurable (S.restrict : ((i : I) → X i) → ((i : S) → X i)) :=
    measurable_pi_iff.mpr (fun i : S => measurable_pi_apply i.val)
  refine ⟨hS.prodMk (measurable_pi_apply j),?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable (measurable_pi_apply j).aemeasurable).mp hF,
    Measure.infinitePi_map_restrict',Measure.infinitePi_map_eval]

/-- A measurable family with almost-everywhere null sections has a null
evaluation event at a fresh coordinate. -/
theorem infinitePi_fresh_coordinate_avoids_null_sections
    (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Set I) (j : I) (hj : j ∉ S) {A : Set (((i : S) → X i) × X j)}
    (hA : MeasurableSet A)
    (hNull : ∀ᵐ v ∂Measure.infinitePi (fun i : S => μ i), μ j (Prod.mk v ⁻¹' A) = 0) :
    Measure.infinitePi μ {ω | (S.restrict ω,ω j) ∈ A} = 0 := by
  let e := fun ω : ((i : I) → X i) => (S.restrict ω,ω j)
  have h := measurePreserving_restrict_with_fresh_coordinate μ S j hj
  change Measure.infinitePi μ (e ⁻¹' A) = 0
  rw [← Measure.map_apply h.measurable hA,h.map_eq]
  exact (Measure.measure_prod_null hA).mpr hNull

end LeanPapers.DirectSums.Risk
