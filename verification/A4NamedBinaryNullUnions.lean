import A4NamedCircleProbabilityPushforward
import A4CodedNullSigmaIdeal

/-! Countable unions in the named null families of the actual pushforward
experiment, including the finite union of exceptional training events. -/

open LeanPapers.DirectSums.Risk A4Probability A4CodedNull
open Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The actual union set of a ground-indexed family of names. Its members
may be arbitrary names, even though the external index is fixed. -/
def namedFamilyUnion {I J : Type} (sets : J → Name I) : Name I := bSet.bv_union (bSet.check'' sets)

theorem namedFamilyUnion_mem {I J : Type} (sets : J → Name I) (x : Name I) :
    (x ∈ᴮ namedFamilyUnion sets) = ⨆ a : J, x ∈ᴮ sets a := by
  let K := bSet.check'' sets
  have he : (x ∈ᴮ bSet.bv_union K) = ⨆ y : Name I, (y ∈ᴮ K) ⊓ (x ∈ᴮ y) :=
    le_antisymm (bSet.mem_bv_union_iff.mp le_rfl) (bSet.mem_bv_union_iff.mpr le_rfl)
  change (x ∈ᴮ bSet.bv_union K) = _
  rw [he]
  refine (bSet.bounded_exists (v := K) (ϕ := fun y => x ∈ᴮ y)
    (h_congr := bSet.B_ext_mem_right)).symm.trans ?_
  change (⨆ a : J, (⊤ : B I) ⊓ (x ∈ᴮ sets a)) = _
  simp only [top_inf_eq]

theorem namedFamilyUnion_contains {I J : Type} (sets : J → Name I) (j : J) :
    (⊤ : B I) ≤ sets j ⊆ᴮ namedFamilyUnion sets := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro x
  rw [← deduction,top_inf_eq,namedFamilyUnion_mem]
  exact le_iSup (fun i : J => x ∈ᴮ sets i) j

theorem binaryDecoderPreimage_namedFamilyUnion_mem {I J : Type} (decoder : Name I) (sets : J → Name I)
    (x : Name I) : (x ∈ᴮ binaryDecoderPreimage decoder (namedFamilyUnion sets)) =
      ⨆ j : J, x ∈ᴮ binaryDecoderPreimage decoder (sets j) := by
  have h (y : Name I) : ((y ∈ᴮ namedFamilyUnion sets) ⊓ (bSet.pair x y ∈ᴮ decoder)) =
      ⨆ j : J, (y ∈ᴮ sets j) ⊓ (bSet.pair x y ∈ᴮ decoder) := by
    rw [namedFamilyUnion_mem,iSup_inf_eq']
  rw [binaryDecoderPreimage_mem]
  simp_rw [h]
  rw [iSup_comm,inf_iSup_eq']
  simp_rw [binaryDecoderPreimage_mem]

private theorem indexedNamedUnion_cover {I J : Type} [Countable J] {Γ : B I}
    (sets : J → Name I) (h : ∀ i, Γ ≤ randomCodedNull (sets i)) :
    ∃ c : Name I, Γ ≤ randomNullCodeValid c ∧
      ∀ i x, Γ ⊓ (x ∈ᴮ sets i) ≤ randomNullCodeCovers c x := by
  by_cases hJ : Nonempty J
  · letI := hJ
    obtain ⟨f,hf⟩ := exists_surjective_nat J
    obtain ⟨c,hValid,hCover⟩ := countable_named_union_cover (sets ∘ f) (fun i => h (f i))
    refine ⟨c,hValid,fun i x => ?_⟩
    obtain ⟨n,rfl⟩ := hf i
    exact hCover n x
  · obtain ⟨c,hValid,_⟩ := exists_joinedCode (fun _ => (∅ : Name I))
    exact ⟨c,le_top.trans hValid,fun i => (hJ ⟨i⟩).elim⟩

/-- A countable collection of coded exceptional events has one exceptional
union in the actual named pushforward family, under its shared condition. -/
theorem binaryPushforwardNullFamily_countableUnion {I J : Type} [Countable J] {Γ : B I}
    (target decoder : Name I) (sets : J → Name I)
    (h : ∀ i, Γ ≤ sets i ∈ᴮ binaryPushforwardNullFamily target decoder) :
    Γ ≤ namedFamilyUnion sets ∈ᴮ binaryPushforwardNullFamily target decoder := by
  have hSub (i : J) : Γ ≤ sets i ⊆ᴮ target :=
    (h i).trans ((binaryPushforwardNullFamily_mem target decoder (sets i)).le.trans inf_le_left)
  have hNull (i : J) : Γ ≤ randomCodedNull (binaryDecoderPreimage decoder (sets i)) :=
    (h i).trans ((binaryPushforwardNullFamily_mem target decoder (sets i)).le.trans inf_le_right)
  obtain ⟨c,hValid,hCover⟩ := indexedNamedUnion_cover (fun i => binaryDecoderPreimage decoder (sets i)) hNull
  rw [binaryPushforwardNullFamily_mem]
  apply le_inf
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction,namedFamilyUnion_mem,inf_iSup_eq']
    exact iSup_le (fun i => bSet.mem_of_mem_subset (inf_le_left.trans (hSub i)) inf_le_right)
  · refine le_iSup_of_le c (le_inf hValid (le_iInf fun z => ?_))
    rw [← deduction,binaryDecoderPreimage_namedFamilyUnion_mem,inf_iSup_eq']
    exact iSup_le (fun i => hCover i z)

#print axioms binaryDecoderPreimage_namedFamilyUnion_mem
#print axioms binaryPushforwardNullFamily_countableUnion

end A4MarkedCircle
