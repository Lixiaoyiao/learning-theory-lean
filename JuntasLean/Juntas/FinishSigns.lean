import Juntas.Selection

/-! Finishing the Walsh test on a group of bits whose partial sum
can realize any offset. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic

variable {α G : Type} [Fintype α] [DecidableEq α] [AddCommGroup G]
  (v : α → G) (F : G → ℝ)
  {S T A : Finset α}

theorem choose_sign {i : α} (hi : i ∉ S) (ht : T ⊆ S) (y : G) (x : Bool)
    (h : select v F S T ((if x then v i else 0) + y) ≠ 0) :
    ∃ U, T ⊆ U ∧ U ⊆ insert i S ∧ U.card ≤ T.card + 1 ∧
      select v F (insert i S) U y ≠ 0 := by
  by_cases hp : select v F (insert i S) T y = 0
  · refine ⟨insert i T,subset_insert _ _,insert_subset_insert _ ht,card_insert_le _ _,?_⟩
    intro hn
    have h₁ := select_step v F hi ht true y
    have h₂ := select_step v F hi ht false y
    simp [chooseBit,signBit,hn,hp] at h₁ h₂
    apply h
    cases x <;> simp only [if_true,if_false,Bool.false_eq_true,zero_add] <;> linarith
  exact ⟨T,Subset.refl _,ht.trans (subset_insert _ _),by omega,hp⟩

theorem choose_aux (ht : T ⊆ S) (hd : Disjoint A S) (x : Cube α)
    (h : select v F S T (bitsum v A x) ≠ 0) :
    ∃ U, T ⊆ U ∧ U ⊆ S ∪ A ∧ U.card ≤ T.card + A.card ∧
      select v F (S ∪ A) U 0 ≠ 0 := by
  induction A using Finset.induction_on generalizing S T with
  | empty =>
    simp only [bitsum,sum_empty] at h
    rw [union_empty,card_empty,add_zero]
    exact ⟨T,Subset.refl _,ht,le_rfl,h⟩
  | insert i A hi ih =>
    rw [bitsum_insert v hi] at h
    rw [disjoint_insert_left] at hd
    obtain ⟨U,h₁,h₂,h₃,h₄⟩ := choose_sign v F hd.1 ht _ _ h
    obtain ⟨R,r₁,r₂,r₃,r₄⟩ := ih h₂ (disjoint_insert_right.mpr ⟨hi,hd.2⟩) h₄
    rw [union_insert,← insert_union,card_insert_of_notMem hi]
    exact ⟨R,h₁.trans r₁,r₂,by omega,r₄⟩

omit [Fintype α] in
theorem offset_needed (F : G → Bool) {i : α}
    (hi : Relevant (F ∘ bitsum v S) i) :
    i ∈ S ∧ ∃ y, signBit (F y) ≠ signBit (F (v i + y)) := by
  obtain ⟨x,hx⟩ := relevant_iff.mp hi
  simp only [Function.comp_apply] at hx
  have h : i ∈ S := by
    by_contra hn
    exact hx (congrArg F (bitsum_flip v hn x).symm)
  refine ⟨h,bitsum v (S.erase i) x,?_⟩
  have he (x : Cube α) : bitsum v S x =
      (if x i then v i else 0) + bitsum v (S.erase i) x := by
    simpa only [insert_erase h] using bitsum_insert v (notMem_erase i S) x
  rw [he,he (flipBit i x),bitsum_flip v (notMem_erase i S),flipBit_self] at hx
  have hn : F (bitsum v (S.erase i) x) ≠ F (v i + bitsum v (S.erase i) x) := by
    cases hxi : x i <;> simp [hxi] at hx
    · exact hx
    exact Ne.symm hx
  exact fun he' => hn (signBit_injective he')

end Juntas.Arithmetic
