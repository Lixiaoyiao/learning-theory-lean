import Juntas.TwentySixLower
import Juntas.SpanError

/-! A decoder has access to public A, a private tape sampled before
the input, and the syndrome through affine tests. The returned support
must work for every fixed true support under the prescribed law. -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace Juntas.Decoding
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] (c : Codec K)
    {u k : ℕ} {δ τ : ℝ}

abbrev Public (K : Type) (u k : ℕ) := SupportIndex u → Tests u k → K
abbrev Response (K : Type) (u k : ℕ) := Labels k → Tests u k → K

def AvailableDecoder {k : ℕ} (hk : 32 ≤ k) (u g q : ℕ) (η : ℝ) :=
  ∃ (Ω : Type) (_I : Fintype Ω) (ν : Law Ω)
    (f : Public K u k → Ω → Response K u k → Finset (SupportIndex u)),
    (∀ A r, Queries K g q (f A r)) ∧ ∀ S : Weight (SupportIndex u) k,
    (values c hk).mean (fun H => ν.mean (fun r =>
      (Law.uniform (Public K u k)).prob (fun A => f A r (planted H A S) ≠ S.val))) ≤ η

theorem reader (h : SizeOK (Fintype.card K) τ u k) :
    AvailableDecoder c h.high u (threshold (Fintype.card K) τ u k)
      (readBudget (Fintype.card K) τ u k) (exp (-(u:ℝ))) := by
  let g := threshold (Fintype.card K) τ u k
  have hr : g ≤ Fintype.card (Tests u k)*Fintype.card (Labels k) := by
    simpa only [Fintype.card_fin] using h.geometry.2.1
  have ht : Fintype.card (Tests u k)*Fintype.card (Labels k) ≤
      nBlocks (Fintype.card K) τ u k * g := by
    simpa only [Fintype.card_fin] using h.block_count.1
  obtain ⟨hf,hb⟩ := read_upper (K := K) (D := Tests u k) (L := Labels k) (N := SupportIndex u) h.geometry.1 hr ht k
  simp only [Fintype.card_fin] at hb
  refine ⟨Unit,inferInstance,Law.uniform _,fun A _ => brute A k,fun A _ => hf A,fun S => ?_⟩
  conv_rhs => rw [← (values c h.high).mean_const (exp _)]
  apply Finset.sum_le_sum
  intro H _
  rcases ((values c h.high).nonneg H).eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  have hh : NonzeroRows H := Law.cond_pos (P := NonzeroRows) hp
  apply mul_le_mul_of_nonneg_left _ hp.le
  change (Law.uniform Unit).mean (fun _ => (Law.uniform (Public K u k)).prob
    (fun A => brute A k (planted H A S) ≠ S.val)) ≤ _
  rw [Law.mean_const]
  exact le_trans (Law.prob_mono _ (fun _ hx => ⟨H,hh,S,hx⟩)) (hb.trans h.read_small)

end Juntas.Decoding
