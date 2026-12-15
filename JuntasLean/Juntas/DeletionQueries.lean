import Juntas.TrialSets
import Juntas.Adaptive

/-! Query complexity of the deletion decoder. The same decoder works
without disclosure of H. It can ask every deletion test in advance. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {K N L Y : Type} [Field K] [DecidableEq K] [Fintype K]
    [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] {m t g : ℕ}
    (A : N → Y) (U : Draws N m t)

def deletions (S : Finset N) := insert S (S.image S.erase)
def questions (K L : Type) [Field K] [Fintype K] [DecidableEq K] [Fintype L]
    [DecidableEq L] (U : Draws N m t) :=
  (univ : Finset (Fin t)).biUnion (fun j => possible L K ×ˢ deletions (U j).val)

def deletionBudget (Q l t m : ℕ) := Q^l*t*(m+1)

theorem question_count :
    (questions K L U).card ≤ deletionBudget (Fintype.card K) (Fintype.card L) t m := by
  refine le_trans card_biUnion_le ?_
  have hv : (possible L K).card ≤ Fintype.card K ^ Fintype.card L := by
    rw [← Fintype.card_fun]
    exact card_le_univ _
  have hd (j : Fin t) : (deletions (U j).val).card ≤ m+1 := by
    refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
    exact card_image_le.trans (weight_card _).le
  calc
    _ ≤ ∑ _ : Fin t, Fintype.card K^Fintype.card L * (m+1) := by
      apply sum_le_sum
      intro j _
      rw [card_product]
      exact Nat.mul_le_mul hv (hd j)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,deletionBudget]
      ring

theorem question_budget (hg : m+g ≤ finrank K Y) :
    Queries K g (deletionBudget (Fintype.card K) (Fintype.card L) t m)
      (collect (K := K) (L := L) A U) := by
  refine nonadaptive (questions K L U) (fun p => spanTest A p.1 p.2) ?_ _ ?_
    (question_count U)
  · rintro ⟨v,V⟩ hh
    obtain ⟨j,_,hp⟩ := mem_biUnion.mp hh
    obtain ⟨hv,hs⟩ := mem_product.mp hp
    apply span_admissible A (mem_possible.mp hv)
    have he := weight_card (U j)
    change V ∈ deletions (U j).val at hs
    rcases mem_insert.mp hs with h|h
    · rw [h,he]; exact hg
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    rw [← hi]
    exact le_trans (Nat.add_le_add_right (card_le_card (erase_subset _ _)) g) (he.symm ▸ hg)
  intro B C he
  apply biUnion_congr rfl
  intro j _
  apply biUnion_congr rfl
  intro v hv
  have ht (S : Finset N) (hs : S ∈ deletions (U j).val) :
      spanTest A v S B ↔ spanTest A v S C :=
    he (v,S) (mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨hv,hs⟩⟩)
  exact filter_congr fun i hi =>
    and_congr (ht _ (mem_insert_self _ _)) (not_congr
      (ht _ (mem_insert_of_mem (mem_image_of_mem _ hi))))

end Juntas.Decoding
