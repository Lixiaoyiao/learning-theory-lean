import Juntas.Hypergeom
import Juntas.SamplingRatios

/-! The bad-overlap probability and the one-trial coverage bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {k m s : ℕ}
    [Nonempty (Weight N k)]

def overlapCost (n k m s : ℕ) : ℝ := k.choose s * ((m:ℝ)/n)^s

theorem overlap_probability (U : Finset N) (hu : U.card ≤ m) (hs : s ≤ k) :
    (Law.uniform (Weight N k)).prob (fun S => s ≤ (S.val ∩ U).card) ≤
      overlapCost (Fintype.card N) k m s := by
  let P (T : Finset N) (S : Weight N k) := T ⊆ S.val
  have h (T : Finset N) (ht : T ∈ powersetCard s U) :
      (Law.uniform _).prob (P T) ≤ (k.choose s:ℝ)/(Fintype.card N).choose s := by
    have he := (mem_powersetCard.mp ht).2
    unfold P
    exact le_of_eq (by simpa only [he] using
      contains_probability (k := k) T (by omega))
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ _ P h).trans ?_)
  · intro S he
    obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq he
    obtain ⟨h₁,h₂⟩ := subset_inter_iff.mp ht
    exact ⟨T,mem_powersetCard.mpr ⟨h₂,ht'⟩,h₁⟩
  rw [overlapCost,card_powersetCard,← mul_div_assoc,mul_comm, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((upper_ratio (card_le_univ U) (hs.trans
    (weight_fits (N := N))) Fintype.card_pos).trans ?_) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (by exact_mod_cast hu) (by positivity)) _

theorem hit_probability (T : Finset N) (ht : T.card ≤ k) :
    ((((k+1-T.card:ℕ):ℝ)/Fintype.card N)^T.card) ≤
      (Law.uniform (Weight N k)).prob (fun U => T ⊆ U.val) := by
  rw [contains_probability T ht]
  exact lower_ratio (card_le_univ T) Fintype.card_pos

end Juntas.Decoding
