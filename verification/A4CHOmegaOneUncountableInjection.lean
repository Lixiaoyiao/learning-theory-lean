import A4CHCheckedIndexedInjection
import Mathlib.SetTheory.Cardinal.Aleph

/-! Pick ω₁ many points of an internally uncountable named set by
ground ordinal recursion. At every step the preceding, pairwise
separated names form an internally countable set. -/

open Lattice Cardinal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev CheckedIndex (B : Type) [NontrivialCompleteBooleanAlgebra B] := (omegaOne : bSet B).type

private def ordinalIndex : CheckedIndex B ≃ (Cardinal.aleph 1).ord.ToType :=
  Equiv.cast (by
    change (bSet.check (𝔹 := B) PSet.aleph_one).type = _
    rw [bSet.check_type',PSet.aleph_one,PSet.card_ex,PSet.ordinalMk_type])

private def indexLt (i j : CheckedIndex B) : Prop := ordinalIndex i < ordinalIndex j

private theorem indexLt_wf : WellFounded (indexLt (B := B)) :=
  InvImage.wf ordinalIndex wellFounded_lt

private theorem countable_preceding (i : CheckedIndex B) : Countable {j // indexLt j i} := by
  have h : (Set.Iio (ordinalIndex i)).Countable :=
    (Cardinal.countable_iff_lt_aleph_one _).mpr (Cardinal.mk_Iio_toType_ord_lt (ordinalIndex i))
  letI : Countable (Set.Iio (ordinalIndex i)) := Set.countable_coe_iff.mpr h
  let e (j : {j // indexLt j i}) : Set.Iio (ordinalIndex i) := ⟨ordinalIndex j.val,j.property⟩
  have he : Function.Injective e :=
    fun _ _ hj => Subtype.ext (ordinalIndex.injective (congrArg Subtype.val hj))
  exact he.countable

private theorem namedIndexedSet_mem {I : Type} (y : I → bSet B) (z : bSet B) :
    (z ∈ᴮ bSet.check'' y) = ⨆ i, z =ᴮ y i := by
  rw [bSet.mem_unfold]
  change (⨆ i : I, (⊤ : B) ⊓ (z =ᴮ y i)) = _
  simp only [top_inf_eq]

private theorem namedIndexedSet_countable {Γ : B} {I : Type} [Countable I] (y : I → bSet B)
    (h : ∀ i j, i ≠ j → Γ ≤ (y i =ᴮ y j)ᶜ) : Γ ≤ bSet.injects_into (bSet.check'' y) bSet.omega := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  obtain ⟨F,hF⟩ := exists_namedInjection_of_indexed_separated y (fun i => bSet.of_nat (e i))
    (fun i => by rw [namedIndexedSet_mem]; exact le_iSup_of_le i bSet.bv_refl)
    (fun _ => bSet.of_nat_mem_omega)
    (fun z => inf_le_right.trans_eq (namedIndexedSet_mem y z)) h
    (fun i j hij => by rw [bSet.of_nat_inj' (fun hh => hij (he hh)),compl_bot]; exact le_top)
  exact le_iSup_of_le F (le_inf (hF.trans (inf_le_left.trans inf_le_left)) (hF.trans inf_le_right))

private theorem exists_point_outside_countable {Γ : B} {Y U : bSet B}
    (hY : Γ ≤ (bSet.injects_into Y bSet.omega)ᶜ) (hU : Γ ≤ bSet.injects_into U bSet.omega) :
    ∃ y : bSet B, Γ ≤ (y ∈ᴮ Y) ⊓ (y ∈ᴮ U)ᶜ := by
  have hSub : Γ ≤ (Y ⊆ᴮ U)ᶜ := by
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    exact (le_inf (bSet.injects_into_trans (bSet.injects_into_of_subset inf_le_right) (inf_le_left.trans hU))
      (inf_le_left.trans hY)).trans_eq inf_compl_eq_bot
  rw [bSet.subset_unfold',compl_iInf] at hSub
  have hEx : Γ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (y ∈ᴮ U)ᶜ := by
    simpa only [imp,compl_sup,compl_compl] using hSub
  exact bSet.exists_convert hEx (bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_neg (h := bSet.B_ext_mem_left)))

private def chooseNextNamedPoint (Γ : B) (Y U : bSet B) : bSet B :=
  if h : ∃ y : bSet B, Γ ≤ (y ∈ᴮ Y) ⊓ (y ∈ᴮ U)ᶜ then Classical.choose h else ∅

private def namedUncountableSequence (Γ : B) (Y : bSet B) : CheckedIndex B → bSet B :=
  indexLt_wf.fix (fun i prev => chooseNextNamedPoint Γ Y
    (bSet.check'' (fun j : {j // indexLt j i} => prev j.val j.property)))

private theorem namedUncountableSequence_spec {Γ : B} {Y : bSet B}
    (hY : Γ ≤ (bSet.injects_into Y bSet.omega)ᶜ) (i : CheckedIndex B) :
    (Γ ≤ namedUncountableSequence Γ Y i ∈ᴮ Y) ∧
      ∀ j, indexLt j i → Γ ≤ (namedUncountableSequence Γ Y i =ᴮ namedUncountableSequence Γ Y j)ᶜ := by
  apply indexLt_wf.induction i
  intro i ih
  let prev (j : {j // indexLt j i}) := namedUncountableSequence Γ Y j.val
  let U := bSet.check'' prev
  have hP (j k : {j // indexLt j i}) (h : j ≠ k) : Γ ≤ (prev j =ᴮ prev k)ᶜ := by
    have hh : ordinalIndex j.val ≠ ordinalIndex k.val := fun he => h (Subtype.ext (ordinalIndex.injective he))
    rcases lt_or_gt_of_ne hh with he | he
    · have hNe := (ih k.val k.property).2 j.val he
      rwa [bSet.bv_eq_symm] at hNe
    · exact (ih j.val j.property).2 k.val he
  letI := countable_preceding i
  have hU : Γ ≤ bSet.injects_into U bSet.omega := namedIndexedSet_countable prev hP
  have hE : ∃ y : bSet B, Γ ≤ (y ∈ᴮ Y) ⊓ (y ∈ᴮ U)ᶜ := exists_point_outside_countable hY hU
  have he : namedUncountableSequence Γ Y i = Classical.choose hE := by
    unfold namedUncountableSequence
    rw [WellFounded.fix_eq]
    change chooseNextNamedPoint Γ Y U = Classical.choose hE
    rw [chooseNextNamedPoint,dif_pos hE]
  have hn := Classical.choose_spec hE
  refine ⟨?_,?_⟩
  · rw [he]
    exact hn.trans inf_le_left
  · intro j hj
    rw [he]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hIn : Γ ⊓ (Classical.choose hE =ᴮ namedUncountableSequence Γ Y j) ≤ Classical.choose hE ∈ᴮ U := by
      rw [namedIndexedSet_mem]
      exact le_iSup_of_le ⟨j,hj⟩ inf_le_right
    exact (le_inf hIn (inf_le_left.trans (hn.trans inf_le_right))).trans_eq inf_compl_eq_bot

/-- Internally uncountable sets admit an actual typed injection of
checked ω₁, without assuming a set-theoretic well-order on the range. -/
theorem exists_namedOmegaOne_injection_of_uncountable {Γ : B} {Y : bSet B}
    (hY : Γ ≤ (bSet.injects_into Y bSet.omega)ᶜ) :
    ∃ f : bSet B, Γ ≤ bSet.is_injective_function (omegaOne : bSet B) Y f := by
  let v := namedUncountableSequence Γ Y
  apply exists_namedInjection_of_indexed_separated (omegaOne : bSet B).func v
  · intro i
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  · exact fun i => (namedUncountableSequence_spec hY i).1
  · exact fun x => inf_le_right.trans_eq (omegaOne_checkedIndex_cover x)
  · intro i j hij
    rw [omegaOne_checkedIndex_sep i j hij,compl_bot]
    exact le_top
  · intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (ordinalIndex.injective h)) with h | h
    · have hh := (namedUncountableSequence_spec hY j).2 i h
      rw [bSet.bv_eq_symm] at hh
      exact hh
    · exact (namedUncountableSequence_spec hY i).2 j h

theorem omegaOne_injects_into_uncountable {Γ : B} {Y : bSet B}
    (hY : Γ ≤ (bSet.injects_into Y bSet.omega)ᶜ) :
    Γ ≤ bSet.injects_into (omegaOne : bSet B) Y := by
  obtain ⟨f,hf⟩ := exists_namedOmegaOne_injection_of_uncountable hY
  exact le_iSup_of_le f (le_inf (hf.trans (inf_le_left.trans inf_le_left)) (hf.trans inf_le_right))

#print axioms exists_namedOmegaOne_injection_of_uncountable

end A4CH
