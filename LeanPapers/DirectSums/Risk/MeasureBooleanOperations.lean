import LeanPapers.DirectSums.Risk.MeasureBooleanAlgebra

/-! Countable Boolean operations on measurable event representatives. -/

namespace LeanPapers.DirectSums.Risk.MeasurableEventGerm

open Set Filter MeasureTheory
open scoped Classical

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ofSet_congr {A B : Set Ω} (he : A = B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ofSet A hA : MeasurableEventGerm μ) = ofSet B hB := by
  subst B
  rfl

theorem ofSet_empty : (ofSet (∅ : Set Ω) MeasurableSet.empty : MeasurableEventGerm μ) = ⊥ := rfl

theorem ofSet_univ : (ofSet (univ : Set Ω) MeasurableSet.univ : MeasurableEventGerm μ) = ⊤ := rfl

theorem ofSet_inter {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ofSet (A ∩ B) (hA.inter hB) : MeasurableEventGerm μ) = ofSet A hA ⊓ ofSet B hB := rfl

theorem ofSet_compl {A : Set Ω} (hA : MeasurableSet A) :
    (ofSet Aᶜ hA.compl : MeasurableEventGerm μ) = (ofSet A hA)ᶜ := by
  symm
  apply compl_unique
  · change (ofSet (A ∩ Aᶜ) (hA.inter hA.compl) : MeasurableEventGerm μ) = ofSet ∅ MeasurableSet.empty
    congr 1
    exact inter_compl_self A
  · change (ofSet (A ∪ Aᶜ) (hA.union hA.compl) : MeasurableEventGerm μ) = ofSet univ MeasurableSet.univ
    congr 1
    exact union_compl_self A

theorem ofSet_iUnion [SFinite μ] [Countable J] (A : J → Set Ω) (hA : ∀ j, MeasurableSet (A j)) :
    (ofSet (⋃ j, A j) (MeasurableSet.iUnion hA) : MeasurableEventGerm μ) =
      ⨆ j, ofSet (A j) (hA j) := by
  let a : MeasurableEventGerm μ := ⨆ j, ofSet (A j) (hA j)
  obtain ⟨B,hB,he⟩ := a.property
  have hB' : ofSet B hB = a := Subtype.ext he
  apply le_antisymm
  · change ofSet (⋃ j, A j) (MeasurableSet.iUnion hA) ≤ a
    rw [← hB']
    apply (ofSet_le_iff _ _).mpr
    have hEach (j : J) : ∀ᵐ x ∂μ, x ∈ A j → x ∈ B :=
      (ofSet_le_iff _ _).mp ((le_iSup (fun j => ofSet (A j) (hA j)) j).trans_eq hB'.symm)
    filter_upwards [ae_all_iff.mpr hEach] with x hx
    exact fun h => let ⟨j,hj⟩ := mem_iUnion.mp h; hx j hj
  · exact iSup_le fun j => (ofSet_le_iff _ _).mpr (Eventually.of_forall
      (fun _ hx => mem_iUnion.mpr ⟨j,hx⟩))

theorem ofSet_iInter [SFinite μ] [Countable J] (A : J → Set Ω) (hA : ∀ j, MeasurableSet (A j)) :
    (ofSet (⋂ j, A j) (MeasurableSet.iInter hA) : MeasurableEventGerm μ) =
      ⨅ j, ofSet (A j) (hA j) := by
  let a : MeasurableEventGerm μ := ⨅ j, ofSet (A j) (hA j)
  obtain ⟨B,hB,he⟩ := a.property
  have hB' : ofSet B hB = a := Subtype.ext he
  apply le_antisymm
  · exact le_iInf fun j => (ofSet_le_iff _ _).mpr (Eventually.of_forall (fun _ hx => mem_iInter.mp hx j))
  · change a ≤ ofSet (⋂ j, A j) (MeasurableSet.iInter hA)
    rw [← hB']
    apply (ofSet_le_iff _ _).mpr
    have hEach (j : J) : ∀ᵐ x ∂μ, x ∈ B → x ∈ A j :=
      (ofSet_le_iff _ _).mp (hB'.le.trans (iInf_le (fun j => ofSet (A j) (hA j)) j))
    filter_upwards [ae_all_iff.mpr hEach] with x hx
    exact fun h => mem_iInter.mpr (fun j => hx j h)

end LeanPapers.DirectSums.Risk.MeasurableEventGerm
