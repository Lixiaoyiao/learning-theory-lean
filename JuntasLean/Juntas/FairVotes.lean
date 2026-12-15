import Juntas.Blocks
import Juntas.Tie

/-! Counting votes while retaining an arbitrary statistic of untouched
coordinates. This gives both the binomial marginal and independence. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Family ι}

theorem double_flip_avg (i : ι) (f : Cube ι → ℝ) :
    2 * avg f = avg fun x => f x + f (flipBit i x) := by
  rw [avg_add,two_mul]
  congr 1
  exact avg_equiv (shift_involutive (unitBit i)).toPerm _ _ fun x =>
    (congrArg f (flipBit_flipBit i x)).symm

theorem fair_votes (hF : Valid F) (k : ℕ) (g : Cube ι → ℝ)
    (hg : ∀ i ∈ positions F, ∀ x, g (flipBit i x) = g x) :
    avg (fun x => if countVotes F x = k then g x else 0) =
      fairCount F.card k * avg g := by
  induction F using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [countVotes,voters,fairCount,avg_const]
  | insert B F hb ih =>
    have hB : B ∈ insert B F := mem_insert_self _ _
    have hs : F ⊆ insert B F := subset_insert _ _
    obtain ⟨i,hi⟩ := hF.1 B hB
    have hi' := hF.disj (Subset.refl _) hb hi
    have he := hg i (mem_positions.mpr ⟨B,hB,hi⟩)
    have hm (k : ℕ) := ih (hF.sub hs) k (fun j hj => hg j (positions_mono hs hj))
    apply (mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num))
    rw [double_flip_avg i,card_insert_of_notMem hb]
    cases k with
    | zero =>
      refine Eq.trans ?_ ((hm 0).trans ?_)
      · apply congrArg avg
        funext x
        rw [count_insert hb,count_insert hb,he,count_flip hi',vote_flip hi]
        cases vote B x <;> simp
      simp [fairCount,pow_succ]
      ring
    | succ k =>
      refine Eq.trans ?_ ((avg_add
        (fun x => if countVotes F x = k+1 then g x else 0)
        (fun x => if countVotes F x = k then g x else 0)).trans ?_)
      · apply congrArg avg
        funext x
        rw [count_insert hb,count_insert hb,he,count_flip hi',vote_flip hi]
        cases vote B x <;> simp [add_comm]
      rw [hm,hm]
      simp only [fairCount,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem vote_probability (hF : Valid F) (k : ℕ) :
    mass (fun x => countVotes F x = k) = fairCount F.card k := by
  rw [show fairCount F.card k = fairCount F.card k * avg (fun _ : Cube ι => 1)
    by rw [avg_const,mul_one]]
  refine Eq.trans ?_ (fair_votes hF _ _ fun _ _ _ => rfl)
  apply congrArg avg
  funext x
  by_cases h : countVotes F x = k <;> simp [h]

theorem vote_exists (hF : Valid F) {k : ℕ} (hk : k ≤ F.card) :
    ∃ x, countVotes F x = k := by
  by_contra! h
  have hp := vote_probability hF k
  have h0 : 0 < fairCount F.card k := by
    have hc := Nat.choose_pos hk
    unfold fairCount
    positivity
  simp [mass,h,avg_const] at hp
  linarith

end Juntas
