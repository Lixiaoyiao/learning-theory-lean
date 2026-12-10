import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Countable support in the product sigma algebra used by random-real forcing. -/

open Set MeasureTheory
open scoped Classical

namespace LeanPapers.DirectSums.Risk

/-- Every event in a product sigma algebra already comes from a countable subproduct,
even when the full index type is uncountable. The factor event is measurable. -/
theorem measurableSet_eq_preimage_countable_coordinates {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] {A : Set (∀ i, X i)} (hA : MeasurableSet A) :
    ∃ S : Set I, S.Countable ∧
      ∃ B : Set (∀ i : S, X i), MeasurableSet B ∧ S.restrict ⁻¹' B = A := by
  let G : Set (Set (∀ i, X i)) :=
    {B | ∃ (i : I) (T : Set (X i)), MeasurableSet T ∧ Function.eval i ⁻¹' T = B}
  have hgen : MeasurableSet[MeasurableSpace.generateFrom G] A :=
    MeasurableSpace.pi_eq_generateFrom_projections ▸ hA
  refine MeasurableSpace.generateFrom_induction G (fun A _ =>
    ∃ S : Set I, S.Countable ∧
      ∃ B : Set (∀ i : S, X i), MeasurableSet B ∧ S.restrict ⁻¹' B = A)
    ?_ ?_ ?_ ?_ A hgen
  · rintro _ ⟨i,T,hT,rfl⟩ _
    let S : Set I := {i}
    let j : S := ⟨i,mem_singleton i⟩
    exact ⟨S,countable_singleton i,(Function.eval j) ⁻¹' T,hT.preimage (measurable_pi_apply j),rfl⟩
  · exact ⟨∅,countable_empty,∅,MeasurableSet.empty,rfl⟩
  · rintro _ _ ⟨S,hS,B,hB,rfl⟩
    exact ⟨S,hS,Bᶜ,hB.compl,preimage_compl⟩
  · intro A _ ih
    choose S hS B hB hEq using ih
    let U := ⋃ k, S k
    let proj (k : ℕ) : (∀ j : U, X j) → (∀ j : S k, X j) := Set.restrict₂ (subset_iUnion S k)
    have hproj (k : ℕ) : Measurable (proj k) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨j,subset_iUnion S k j.property⟩ : U)
    refine ⟨U,Set.countable_iUnion hS,⋃ k, proj k ⁻¹' B k,
      MeasurableSet.iUnion (fun k => (hB k).preimage (hproj k)),?_⟩
    ext x
    simp only [mem_preimage,mem_iUnion]
    exact exists_congr fun k => by
      have h (k : ℕ) : proj k (U.restrict x) = (S k).restrict x := rfl
      rw [h,← hEq k]
      rfl

/-- A measurable real code in a product sigma algebra is unchanged when one changes
coordinates outside a single countable set. -/
theorem measurable_code_countable_coordinates {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] {f : (∀ i, X i) → (ℕ → Bool)} (hf : Measurable f) :
    ∃ S : Set I, S.Countable ∧ ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y := by
  have hBit (k : ℕ) : MeasurableSet {x | f x k = true} :=
    measurableSet_eq_fun ((measurable_pi_apply k).comp hf) measurable_const
  choose S hS B _ hEq using fun k => measurableSet_eq_preimage_countable_coordinates (hBit k)
  refine ⟨⋃ k, S k,Set.countable_iUnion hS,fun x y hxy => ?_⟩
  funext k
  have he : (S k).restrict x = (S k).restrict y :=
    funext fun i => hxy i (mem_iUnion.mpr ⟨k,i.property⟩)
  have h : f x k = true ↔ f y k = true := by
    change x ∈ {z | f z k = true} ↔ y ∈ {z | f z k = true}
    rw [← hEq k]
    change (S k).restrict x ∈ B k ↔ (S k).restrict y ∈ B k
    rw [he]
  cases hx : f x k <;> cases hy : f y k <;> simp_all

end LeanPapers.DirectSums.Risk
