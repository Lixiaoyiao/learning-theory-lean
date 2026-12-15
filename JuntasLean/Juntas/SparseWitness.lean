import Juntas.SparseReduction
import Juntas.BinaryBounds

/-! From fixed-secret success to a distinguisher for the uniform weight-k
secret, with the exact dyadic noise rate and the finite loss threshold. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

abbrev Weight (J : Type) [Fintype J] (k : ℕ) := ↥(powersetCard k (univ : Finset J))

variable {J α : Type} [Fintype J] [DecidableEq J] [Fintype α]
  {b k N M L : ℕ} {η γ : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1}

omit [DecidableEq J] in
theorem weight_inhabited (h : k ≤ Fintype.card J) : Nonempty (Weight J k) := by
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq (s := (univ : Finset J)) (by simpa using h)
  exact ⟨⟨S,mem_powersetCard.mpr ⟨hS,he⟩⟩⟩

omit [DecidableEq J] in
theorem exists_layout (h : b*(Fintype.card J+1) ≤ Fintype.card α) :
    Nonempty (Layout (Fin b) J (Fin (Fintype.card α - b*(Fintype.card J+1))) α) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_fin,mul_comm _ b]
  omega

theorem SparseGap.average [Nonempty (Weight J k)] (hs : SparseGap h₀ h₁ J b k M γ) :
    ∃ D : (Fin M → Fin b → Example (Cube J)) → ℝ, Test D ∧
      γ < ((Law.uniform (Weight J k)).bind fun S =>
        ((sparseRow h₀ h₁ S.val).iid b).iid M).mean D -
        (((Law.uniform _).iid b).iid M).mean D := by
  obtain ⟨D,ht,hd⟩ := hs
  refine ⟨D,ht,?_⟩
  rw [Law.mean_bind,Law.mean_uniform]
  apply lt_sub_iff_add_lt.mpr
  conv_lhs => rw [← avg_const (α := Weight J k)
    (γ + (((Law.uniform (Example (Cube J))).iid b).iid M).mean D)]
  unfold avg
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro S _
  exact lt_sub_iff_add_lt.mp (hd S.val (mem_powersetCard.mp S.property).2)

theorem SparseGap.weaken (hs : SparseGap h₀ h₁ J b k M γ) {δ : ℝ} (hδ : δ ≤ γ) :
    SparseGap h₀ h₁ J b k M δ := by
  obtain ⟨D,ht,hd⟩ := hs
  exact ⟨D,ht,fun S h => lt_of_le_of_lt hδ (hd S h)⟩

theorem SparseGap.one_third (hL : 128 ≤ L) (hn : N ≤ 2^(4*L))
    (hm : (6*M)^512 ≤ N^b) (he : η = 1/2^L)
    (hs : SparseGap h₀ h₁ J b k M (1/2 - M * binaryLoss b η)) :
    SparseGap h₀ h₁ J b k M (1/3) := by
  apply hs.weaken
  rw [he]
  linarith only [binary_loss_budget hL hn hm]

end Juntas
