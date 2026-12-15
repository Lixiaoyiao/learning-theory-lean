import Juntas.GroupRelations
import Juntas.Auxiliary

/-! Proposition 29, with arbitrary supports in a larger public row,
arbitrary dummy positions and arbitrary bit permutation. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic
variable {J D α κ : Type} {b : ℕ}
    [DecidableEq D] [Fintype D] [Fintype α] [DecidableEq α] [DecidableEq J]
    (e : Layout (D × Fin b) J κ α)

omit [Fintype α] [DecidableEq D] in
theorem spare {S : Finset J} (h : 1 ≤ S.card) (i : α) :
    ∃ a ∈ groupList S, i ∉ bitsOf e {a} := by
  by_cases hi : i ∈ bitsOf e {none}
  · obtain ⟨j,hj⟩ := card_pos.mp h
    have hd : Disjoint ({none} : Finset (Option J)) {some j} := by simp
    exact ⟨some j,mem_insert_of_mem (mem_image_of_mem _ hj),
      disjoint_left.mp (disjoint_bits e hd) hi⟩
  exact ⟨none,mem_insert_self _ _,hi⟩

omit [DecidableEq D] in
theorem run_count {V : Finset (Option J)} {a : Option J} (ha : a ∈ V) :
    (runs (D := D) (V.erase a)).card = Fintype.card D * (V.card-1) := by
  rw [runs,card_product,card_erase_of_mem ha,card_univ,mul_comm]

theorem arithmetic_29 (F : (D → Cyclic b) → Bool) (S : Finset J) (h : 1 ≤ S.card)
    (i : α) (hi : Relevant (rowFn e (binaryVec b D).symm F S) i) :
    ∃ s, s i = true ∧ hat (signBit ∘ rowFn e (binaryVec b D).symm F S) s ≠ 0 ∧
      wt s ≤ Fintype.card D*b + Fintype.card D*S.card + 1 := by
  rw [arithmetic_eq] at hi ⊢
  obtain ⟨a,ha,hn⟩ := spare e h i
  let W := runs (D := D) ((groupList S).erase a)
  have hd : Disjoint ({a} : Finset (Option J)) ((groupList S).erase a) := by simp
  obtain ⟨s,hs,hh,hc⟩ := witness (signedWeight e) F (wire e) W (signedAxis b)
    (signed_weight e) (split_bits e ha) (disjoint_bits e hd) (any_offset e a) hn hi
  have hw : W.card = Fintype.card D * S.card := by
    unfold W
    rw [run_count (D := D) ha,group_count,Nat.add_sub_cancel]
  have hu : (bitsOf e {a}).card ≤ Fintype.card D*b := by
    simpa only [runs,card_product,card_univ,card_singleton,one_mul] using
      group_card (wire e) (runs (D := D) {a})
  rw [hw] at hc
  exact ⟨s,hs,hh,by omega⟩

end Juntas.Arithmetic
