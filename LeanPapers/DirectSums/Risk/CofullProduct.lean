import LeanPapers.DirectSums.Risk.CofullIdeal
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Every conull set in a completed finite product of these measures
contains a rectangle with conull sides. -/

namespace LeanPapers.DirectSums.Risk.CofullIdeal

open Set MeasureTheory
open scoped ENNReal

variable {α ι : Type*} (I : CofullIdeal α)

private def predictableRectangle (s : Set (ι → α)) : Prop :=
  ∃ U : ι → Set α, (∀ i, I.null (U i)ᶜ) ∧
    (univ.pi U ⊆ s ∨ univ.pi U ⊆ sᶜ)

@[reducible] private def rectangleSpace : MeasurableSpace (ι → α) where
  MeasurableSet' := I.predictableRectangle
  measurableSet_empty := ⟨fun _ => univ,fun _ => by simpa using I.empty_mem,
    Or.inr (by simp)⟩
  measurableSet_compl _ h := by
    obtain ⟨U,hU,h⟩ := h
    exact ⟨U,hU,by simpa using h.symm⟩
  measurableSet_iUnion f h := by
    classical
    choose U hU hRect using h
    let V (i : ι) := ⋂ n, U n i
    have hV : ∀ i, I.null (V i)ᶜ := by
      intro i
      rw [show (V i)ᶜ = ⋃ n, (U n i)ᶜ from compl_iInter (fun n => U n i)]
      exact I.iUnion_mem _ (fun n => hU n i)
    have hSub (n : ℕ) : univ.pi V ⊆ univ.pi (U n) := fun x hx i hi =>
      mem_iInter.mp (hx i hi) n
    refine ⟨V,hV,?_⟩
    by_cases he : ∃ n, univ.pi (U n) ⊆ f n
    · obtain ⟨n,hn⟩ := he
      exact Or.inl ((hSub n).trans (hn.trans (subset_iUnion f n)))
    · refine Or.inr (fun x hx hxf => ?_)
      obtain ⟨n,hn⟩ := mem_iUnion.mp hxf
      exact ((hRect n).resolve_left (fun h => he ⟨n,h⟩)) (hSub n hx) hn

private theorem projection_rectangle (i : ι) {s : Set α}
    (hs : @MeasurableSet α I.space s) : I.predictableRectangle ((fun p : ι → α => p i) ⁻¹' s) := by
  classical
  rcases (I.measurable_space_iff s).mp hs with h | h
  · let U (j : ι) := if j = i then sᶜ else univ
    have hU (j : ι) : I.null (U j)ᶜ := by
      unfold U
      split
      · simpa using h
      · simpa using I.empty_mem
    refine ⟨U,hU,Or.inr (fun x hx => ?_)⟩
    have hi := hx i (mem_univ _)
    simpa [U] using hi
  · let U (j : ι) := if j = i then s else univ
    have hU (j : ι) : I.null (U j)ᶜ := by
      unfold U
      split
      · exact h
      · simpa using I.empty_mem
    refine ⟨U,hU,Or.inl (fun x hx => ?_)⟩
    have hi := hx i (mem_univ _)
    simpa [U] using hi

/-- On a conull rectangle, any measurable product set has constant membership. -/
theorem measurableSet_pi_rectangle {s : Set (ι → α)}
    (hs : letI := I.space; MeasurableSet s) :
    ∃ U : ι → Set α, (∀ i, I.null (U i)ᶜ) ∧
      (univ.pi U ⊆ s ∨ univ.pi U ⊆ sᶜ) := by
  letI := I.space
  have hle : MeasurableSpace.pi ≤ I.rectangleSpace (ι := ι) := by
    rw [MeasurableSpace.pi]
    apply iSup_le
    intro i t ht
    obtain ⟨u,hu,rfl⟩ := ht
    exact I.projection_rectangle i hu
  exact hle s hs

/-- Finite product probability of the cofull measure. -/
noncomputable def productMeasure (ι : Type*) [Fintype ι] :
    letI := I.space
    Measure (ι → α) :=
  letI := I.space
  Measure.pi (fun _ : ι => I.measure)

instance productMeasure_isProbability [Fintype ι] :
    letI := I.space
    IsProbabilityMeasure (I.productMeasure ι) := by
  letI := I.space
  unfold productMeasure
  infer_instance

theorem productMeasure_box_full [Fintype ι] {U : ι → Set α}
    (hU : ∀ i, I.null (U i)ᶜ) :
    I.productMeasure ι (univ.pi U) = 1 := by
  letI := I.space
  unfold productMeasure
  rw [Measure.pi_pi]
  simp [fun i => I.measure_eq_one_of_compl_null (hU i)]

/-- Even after completion, a product full-measure set contains a
rectangle with every side conull. -/
theorem full_product_contains_rectangle [Fintype ι] {s : Set (ι → α)}
    (hs : letI := I.space; NullMeasurableSet s (I.productMeasure ι))
    (hfull : I.productMeasure ι s = 1) :
    ∃ U : ι → Set α, (∀ i, I.null (U i)ᶜ) ∧ univ.pi U ⊆ s := by
  letI := I.space
  obtain ⟨t,htsub,ht,htae⟩ := hs.exists_measurable_subset_ae_eq
  have htFull : I.productMeasure ι t = 1 := (measure_congr htae).trans hfull
  obtain ⟨U,hU,hRect⟩ := I.measurableSet_pi_rectangle ht
  refine ⟨U,hU,?_⟩
  rcases hRect with h | h
  · exact h.trans htsub
  · have hz : I.productMeasure ι tᶜ = 0 := (prob_compl_eq_zero_iff ht).mpr htFull
    have hz' := measure_mono_null h hz
    rw [I.productMeasure_box_full hU] at hz'
    exact False.elim (one_ne_zero hz')

/-- A completed-measurable finite-product set has measure zero or one. -/
theorem productMeasure_eq_zero_or_one [Fintype ι] {s : Set (ι → α)}
    (hs : letI := I.space; NullMeasurableSet s (I.productMeasure ι)) :
    I.productMeasure ι s = 0 ∨ I.productMeasure ι s = 1 := by
  letI := I.space
  obtain ⟨t,ht,hta⟩ := hs
  rw [measure_congr hta]
  obtain ⟨U,hU,h⟩ := I.measurableSet_pi_rectangle ht
  have hBox := I.productMeasure_box_full hU
  rcases h with h | h
  · exact Or.inr (le_antisymm (prob_le_one) (hBox ▸ measure_mono h))
  · have htFull : I.productMeasure ι tᶜ = 1 := le_antisymm prob_le_one
      (hBox ▸ measure_mono h)
    exact Or.inl (by simpa using (prob_compl_eq_zero_iff ht.compl).mpr htFull)

end LeanPapers.DirectSums.Risk.CofullIdeal
