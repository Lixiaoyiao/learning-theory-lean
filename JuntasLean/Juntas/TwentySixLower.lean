import Juntas.QueryPrice

/-! Theorem 26, lower half. The public tree can depend on A, H and
the entire random tape. The entropy loss uses the actual, conditioned
law of H. The bound is uniform over the trees and tapes. -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace Juntas.Decoding

abbrev SupportIndex (u : ℕ) := Fin (population u)
abbrev Tests (u k : ℕ) := Fin (height u k)
abbrev Labels (k : ℕ) := Fin (k/2)
abbrev Probes (K Ω : Type) (u k : ℕ) :=
  (Fin k → Labels k → K) → (SupportIndex u → Tests u k → K) →
    Ω → (Labels k → Tests u k → K) → Finset (SupportIndex u)

variable {K Ω : Type} [Field K] [Fintype K] [DecidableEq K] (c : Codec K)
    {u k q : ℕ} [Fintype Ω] {δ τ ε : ℝ}

theorem supportExists (u k : ℕ) (hk : k ≤ 8*u) : Nonempty (Weight (SupportIndex u) k) :=
  weight_inhabited (by rw [Fintype.card_fin]; exact hk.trans (population_size u))

def supportSuccess [Nonempty (Weight (SupportIndex u) k)] (hk : 32 ≤ k)
    (ν : Law Ω) (f : Probes K Ω u k) :=
  (values c hk).mean fun H => (Law.uniform _).mean fun A => ν.mean fun r =>
    (Law.uniform (Weight (SupportIndex u) k)).prob (fun S =>
      f H A r (planted H A S) = S.val)

theorem lower_26 [Nonempty (Weight (SupportIndex u) k)]
    (h : SizeOK (Fintype.card K) τ u k) (hd : Critical (Fintype.card K) δ)
    (hw : Window δ k) (ν : Law Ω) (f : Probes K Ω u k)
    (hf : ∀ H A r, Queries K (threshold (Fintype.card K) τ u k) q (f H A r))
    (hq : (q:ℝ) ≤ budget u k (theta τ δ-ε)) :
    supportSuccess c h.high ν f ≤ lowerError (Fintype.card K) τ δ ε u k := by
  letI : Nonempty (SupportIndex u) := ⟨⟨0,population_pos _⟩⟩
  have he := adaptive_lower ν (values c h.high) f hf hw.fits (momentOrder u k)
  simp only [Fintype.card_fin] at he
  refine he.trans (le_trans (add_le_add ?_ le_rfl) (h.compare_lower hq))
  exact (Law.prob_mono _ (fun _ hx hh => hx hh.1)).trans (lemma_27 c hd hw)

def LowSuccess (c : Codec K) (τ δ ε η : ℝ) (u k : ℕ) :=
  ∃ (hk : 32 ≤ k) (hs : Nonempty (Weight (SupportIndex u) k)),
    ∀ (Ω : Type) [Fintype Ω] (ν : Law Ω) (q : ℕ) (f : Probes K Ω u k),
      (∀ H A r, Queries K (threshold (Fintype.card K) τ u k) q (f H A r)) →
      (q:ℝ) ≤ budget u k (theta τ δ-ε) →
      @supportSuccess K Ω _ _ _ c u k _ hs hk ν f < η

theorem lower_limit_26 {m : ℕ → ℕ} (h : Regime m)
    (hd : Critical (Fintype.card K) δ) (hτ : 0 < τ) (hε : 0 < ε)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in atTop, LowSuccess c τ δ ε η u (m u) := by
  filter_upwards [h.large (Fintype.one_lt_card (α := K)) hτ,h.grows.eventually hd.window,
    (error_lower_tends h Fintype.one_lt_card hτ hd hε).eventually (gt_mem_nhds hη)]
      with u hu hw he
  letI hs := supportExists u (m u) hu.bound
  refine ⟨hu.high,hs,?_⟩
  intro Ω _ ν q f hf hq
  exact (lower_26 c hu hd hw ν f hf hq).trans_lt he

end Juntas.Decoding
