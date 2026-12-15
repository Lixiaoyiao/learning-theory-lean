import Juntas.MajorityBasis
import Juntas.Blocks
import Juntas.Eliminate
import Mathlib.Data.Finset.Powerset

/-! Small-column codes used in the two-flip word basis. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def checkSum (x : Cube α) : Bool := parity (fun _ => true) x

theorem check_unit (i : α) : checkSum (unitBit i) = true := by
  apply signBit_injective
  rw [checkSum,parity_sign,chi_unitBit]

omit [DecidableEq α] in
theorem check_add (x y : Cube α) :
    checkSum (shift x y) = (checkSum x ^^ checkSum y) := parity_shift _ _ _

theorem weight_unit (i : α) : wt (unitBit i) = 1 := by
  have he : supp (unitBit i) = {i} := by ext j; simp [unitBit]
  rw [wt,he,card_singleton]

theorem one_bit {x : Cube α} (hx : wt x = 1) : ∃ i, x = unitBit i := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hx
  refine ⟨i,?_⟩
  rw [← mask_supp x,hi]
  funext j; simp [mask,unitBit]

theorem two_bits {x : Cube α} (hx : wt x = 2) :
    ∃ i j, i ≠ j ∧ x = shift (unitBit i) (unitBit j) := by
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hx
  refine ⟨i,j,hij,?_⟩
  rw [← mask_supp x,he]
  funext a
  by_cases ha : a = i
  · subst a; simp [mask,shift,unitBit,hij]
  simp [mask,shift,unitBit,ha]

theorem check_two {x : Cube α} (hx : wt x = 2) : checkSum x = false := by
  obtain ⟨i,j,_,rfl⟩ := two_bits hx
  rw [check_add,check_unit,check_unit]
  rfl

theorem even_weight {x : Cube α} (hx : x ≠ zeros _) (h : checkSum x = false) :
    2 ≤ wt x := by
  by_contra! h'
  have hz := (wt_eq_zero x).not.mpr hx
  obtain ⟨i,rfl⟩ := one_bit (show wt x = 1 by omega)
  rw [check_unit] at h
  contradiction

def evens (α : Type) [Fintype α] [DecidableEq α] : Finset (Cube α) := univ.filter fun x => checkSum x = false

theorem evens_size (i : α) : 2 * (evens α).card = 2 ^ Fintype.card α := by
  let O : Finset (Cube α) := univ.filter fun x => ¬checkSum x = false
  have he : (evens α).image (flipBit i) = O := by
    ext x
    simp only [mem_image,evens,O,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [flipBit,check_add,hy,check_unit]; decide
    intro hx
    exact ⟨flipBit i x,by simpa [flipBit,check_add,check_unit] using hx,flipBit_flipBit i _⟩
  have hh := card_image_of_injective (evens α) (shift_involutive (unitBit i)).injective
  change ((evens α).image (flipBit i)).card = _ at hh
  rw [he] at hh
  have ht : (evens α).card + O.card = (univ : Finset (Cube α)).card :=
    card_filter_add_card_filter_not (fun x : Cube α => checkSum x = false)
  rw [hh,card_univ] at ht
  simpa [two_mul,Cube] using ht

def colMat (V : α → Cube β) (j : β) (i : α) := V i j

omit [Fintype β] [DecidableEq β] in
theorem colMat_unit (V : α → Cube β) (i : α) :
    mat (colMat V) (unitBit i) = V i := by
  funext j
  apply signBit_injective
  rw [mat,parity_sign,chi_unitBit]; rfl

theorem column_minimum (V : α → Cube β) (hi : Function.Injective V)
    (hn : ∀ i, V i ≠ zeros _) (hc : ∀ i, checkSum (V i) = false)
    (v : Cube α) (hv : wt v ≤ 2) (hz : v ≠ zeros _) :
    2 ≤ wt (mat (colMat V) v) := by
  have hp := (wt_eq_zero v).not.mpr hz
  rcases (show wt v = 1 ∨ wt v = 2 by omega) with hh|hh
  · obtain ⟨i,rfl⟩ := one_bit hh
    rw [colMat_unit]
    exact even_weight (hn i) (hc i)
  obtain ⟨i,j,hij,rfl⟩ := two_bits hh
  rw [mat_linear,colMat_unit,colMat_unit]
  exact even_weight ((shift_eq_zeros _ _).not.mpr (hi.ne hij)) (by rw [check_add,hc,hc]; rfl)

omit [DecidableEq β] in
theorem column_maximum (V : α → Cube β) (hw : ∀ i, wt (V i) = 2)
    (v : Cube α) (hv : wt v ≤ 2) : wt (mat (colMat V) v) ≤ 2 * wt v := by
  by_cases hz : wt v = 0
  · rw [(wt_eq_zero _).mp hz,(mat_linear _).zero,wt_zeros,wt_zeros]
  rcases (show wt v = 1 ∨ wt v = 2 by omega) with hh|hh
  · obtain ⟨i,rfl⟩ := one_bit hh
    rw [colMat_unit,hw,hh]
  rw [hh]
  obtain ⟨i,j,_,rfl⟩ := two_bits hh
  rw [mat_linear,colMat_unit,colMat_unit]
  exact (wt_shift _ _).trans (by rw [hw,hw])


theorem even_columns (ha : Fintype.card α ≤ 502) (hb : 10 ≤ Fintype.card β) :
    ∃ A : β → Cube α, ∀ v, wt v ≤ 2 → v ≠ zeros _ → 2 ≤ wt (mat A v) := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
  let S := (evens β).erase (zeros _)
  have hz : zeros β ∈ evens β := by
    simp only [evens,mem_filter,mem_univ,true_and,checkSum]
    rw [parity_symm,parity_zero]
  have hc : Fintype.card α ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    have hh := evens_size j
    have hh' := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    unfold S
    rw [card_erase_of_mem hz]
    omega
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hc
  let V := fun i => (p i).val
  have hi : Function.Injective V := Subtype.val_injective.comp p.injective
  have hn (i) : V i ≠ zeros _ := (mem_erase.mp (p i).property).1
  have he (i) : checkSum (V i) = false := (mem_filter.mp (mem_erase.mp (p i).property).2).2
  exact ⟨colMat V,column_minimum V hi hn he⟩

theorem pair_columns (ha : Fintype.card α ≤ 13) (hb : 6 ≤ Fintype.card β) :
    ∃ A : β → Cube α, (∀ v, wt v ≤ 2 → v ≠ zeros _ → 2 ≤ wt (mat A v)) ∧
      ∀ v, wt v ≤ 2 → wt (mat A v) ≤ 2 * wt v := by
  let S := powersetCard 2 (univ : Finset β)
  have hc : Fintype.card α ≤ Fintype.card S := by
    unfold S
    rw [Fintype.card_coe,card_powersetCard,card_univ]
    exact ha.trans ((show 13 ≤ Nat.choose 6 2 by decide).trans (Nat.choose_le_choose _ hb))
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hc
  let V := fun i => mask (p i).val
  have hi : Function.Injective V := by
    intro i j he
    apply p.injective
    exact Subtype.ext (by simpa [V] using congrArg supp he)
  have hw (i) : wt (V i) = 2 := by
    rw [show V i = mask (p i).val from rfl,wt,supp_mask]
    exact (mem_powersetCard.mp (p i).property).2
  have hn (i) : V i ≠ zeros _ := (wt_eq_zero _).not.mp (by rw [hw]; decide)
  exact ⟨colMat V,column_minimum V hi hn (fun i => check_two (hw i)),column_maximum V hw⟩

end Juntas.Decoding
