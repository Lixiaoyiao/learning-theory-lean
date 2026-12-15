import Juntas.Cascade

/-! One additional bit per binary word suffices, independently of
the number of digits in that word. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic
variable {I α G : Type} [DecidableEq α] [Fintype α] [AddCommGroup G]
    (v : α → G) (F : G → ℝ)
    {S T : Finset α} {b : ℕ} (p : I → Fin b → α)

def groupSet (W : Finset I) := W.biUnion (fun i => wordSet (p i))

omit [Fintype α] in
@[simp] theorem mem_group {W : Finset I} {x : α} :
    x ∈ groupSet p W ↔ ∃ i ∈ W, ∃ j, p i j = x := by simp [groupSet,wordSet]

theorem many_words (W : Finset I) (g : I → G)
    (hg : ∀ i j, v (p i j) = 2^j.val • g i)
    (ht : T ⊆ S) (h : select v F S T ≠ 0) :
    ∃ U, T ⊆ U ∧ U ⊆ S ∪ groupSet p W ∧ U.card ≤ T.card + W.card ∧
      select v F (S ∪ groupSet p W) U ≠ 0 := by
  induction W using Finset.induction_on with
  | empty =>
    simp only [groupSet,biUnion_empty,union_empty,card_empty,add_zero]
    exact ⟨T,Subset.refl _,ht,le_rfl,h⟩
  | insert i W hi ih =>
    obtain ⟨U,h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨R,r₁,r₂,r₃,r₄⟩ :=
      double_word v F (p i) (g i) (hg i) h₂ h₄ 1 (by simp)
    have he : groupSet p (insert i W) = groupSet p W ∪ wordSet (p i) := by
      ext x
      simp [wordSet]
      exact or_comm
    rw [he,← union_assoc,card_insert_of_notMem hi]
    exact ⟨R,h₁.trans r₁,r₂,by omega,r₄⟩

omit [Fintype α] in
theorem group_card (W : Finset I) :
    (groupSet p W).card ≤ W.card*b := by
  apply le_trans card_biUnion_le
  calc
    _ ≤ ∑ _ ∈ W, b := by
      refine sum_le_sum (fun i _ => ?_)
      exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])
    _ = _ := by simp

end Juntas.Arithmetic
