import A4BooleanGridArithmetic

/-! Strict rational sublevels of arbitrary named rounded real cuts. -/

open Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The exact strict real-to-rational graph used for completed
measurability of internal section probabilities. -/
def modelRealRationalLessGraph (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  let R := roundedCutCarrier B
  bSet.mk (ℚ × R.type) (fun a => bSet.pair (R.func a.2) (rationalTag a.1))
    (fun a => R.bval a.2 ⊓ (checkedCut a.1 ⊆ᴮ R.func a.2)ᶜ)

theorem modelRealRationalLessGraph_mem (C : bSet B) (q : ℚ) :
    (bSet.pair C (rationalTag q) ∈ᴮ modelRealRationalLessGraph B) =
      (C ∈ᴮ roundedCutCarrier B) ⊓ (checkedCut q ⊆ᴮ C)ᶜ := by
  let R := roundedCutCarrier B
  rw [modelRealRationalLessGraph,bSet.mem_unfold]
  change (⨆ a : ℚ × R.type, (R.bval a.2 ⊓ (checkedCut a.1 ⊆ᴮ R.func a.2)ᶜ) ⊓
      (bSet.pair C (rationalTag q) =ᴮ bSet.pair (R.func a.2) (rationalTag a.1))) =
      (C ∈ᴮ R) ⊓ (checkedCut q ⊆ᴮ C)ᶜ
  apply le_antisymm
  · apply iSup_le
    rintro ⟨p,i⟩
    let D := R.func i
    let Δ := (R.bval i ⊓ (checkedCut p ⊆ᴮ D)ᶜ) ⊓
      (bSet.pair C (rationalTag q) =ᴮ bSet.pair D (rationalTag p))
    have he := bSet.pair_eq_pair_iff.mp (show Δ ≤ _ from inf_le_right)
    by_cases hp : p = q
    · subst p
      exact le_inf (bSet.mem_congr (bSet.bv_symm he.1) bSet.bv_refl
        (bSet.mem_mk'' (x := R) (a := i) (inf_le_left.trans inf_le_left)))
        ((le_inf (bSet.bv_symm he.1) (inf_le_left.trans inf_le_right)).trans
          ((bSet.B_ext_neg (h := bSet.B_ext_subset_right)) D C))
    · exact (he.2.trans_eq (modelRationalNameTag_neq (fun h => hp h.symm))).trans bot_le
  · rw [bSet.mem_unfold,iSup_inf_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le (q,i)
    let D := R.func i
    have he : (R.bval i ⊓ (C =ᴮ D)) ⊓ (checkedCut q ⊆ᴮ C)ᶜ ≤ C =ᴮ D :=
      inf_le_left.trans inf_le_right
    exact le_inf (le_inf (inf_le_left.trans inf_le_left)
      ((le_inf he inf_le_right).trans ((bSet.B_ext_neg (h := bSet.B_ext_subset_right)) C D)))
      (bSet.pair_congr he bSet.bv_refl)

#print axioms modelRealRationalLessGraph_mem

end A4BooleanReal

