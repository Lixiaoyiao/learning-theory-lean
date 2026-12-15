import Juntas.Words
import Juntas.FinishSigns

/-! The general Fourier witness: the only auxiliary assumption is
surjectivity of the spare group's sum. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic
variable {I α G : Type} [DecidableEq α] [Fintype α] [AddCommGroup G]
    (v : α → G) (F : G → Bool)
    {S T A : Finset α} {b : ℕ} (p : I → Fin b → α) {i : α}

theorem witness (W : Finset I) (g : I → G)
    (hg : ∀ u j, v (p u j) = 2^j.val • g u)
    (he : S = groupSet p W ∪ A)
    (hd : Disjoint A (groupSet p W)) (hs : Function.Surjective (bitsum v A))
    (hn : i ∉ A)
    (hi : Relevant (F ∘ bitsum v S) i) :
    ∃ s, s i = true ∧ hat (signBit ∘ (F ∘ bitsum v S)) s ≠ 0 ∧ wt s ≤ A.card+W.card+1 := by
  obtain ⟨hi',hy⟩ := offset_needed v F hi
  have hj : i ∈ groupSet p W := (mem_union.mp (he ▸ hi')).resolve_right hn
  have hp := pick_first v (signBit ∘ F) (i := i) hy
  obtain ⟨T,h₁,h₂,h₃,h₄⟩ := many_words v (signBit ∘ F) p W g hg (Subset.refl _) hp
  rw [singleton_union,insert_eq_of_mem hj] at h₂ h₄
  obtain ⟨y,hy'⟩ := Function.ne_iff.mp h₄
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨U,hu,_,hc,hu'⟩ := choose_aux v (signBit ∘ F) h₂ hd x hy'
  rw [← he] at hu'
  refine ⟨mask U,by simp [mask,hu (h₁ (mem_singleton_self _))],?_,?_⟩
  · simpa only [select,hat,Function.comp_apply,add_zero] using hu'
  rw [wt,supp_mask]
  rw [card_singleton] at h₃
  omega

end Juntas.Arithmetic
