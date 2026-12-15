import Juntas.LearnRate

/-! Combining the exact public decoder with a PAC guarantee at any
smaller allowed error. The learner can be specified at a relevance
bound larger than the true number of active input bits. -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace Juntas.Decoding
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Module F2 K] (c : Codec K)
    {u k r m : ℕ}

structure PACMachine (n m : ℕ) where
  H : Type
  Ω : Type
  [outputs : Fintype H]
  [coins : Fintype Ω]
  ν : Law Ω
  eval : H → Cube (Fin n) → Ω → Bool
  train : Learner (Cube (Fin n)) H m

attribute [instance] PACMachine.outputs PACMachine.coins

def PACMachine.good {n m : ℕ} (A : PACMachine n m) (r : ℕ) (ε : ℝ) :=
  ∀ f : Cube (Fin n) → Bool, IsJunta f r →
    2/3 ≤ success A.ν A.eval A.train (labeled f) ε

theorem PACMachine.weaken {n m : ℕ} {A : PACMachine n m}
    {R r : ℕ} {ε η : ℝ} (h : A.good R ε) (hr : r ≤ R) (he : ε ≤ η) : A.good r η := by
  rintro f ⟨S,hs,hf⟩
  exact (h _ ⟨S,hs.trans hr,hf⟩).trans
    (Law.prob_mono _ (fun _ hx => hx.trans he))

def decodingRun (A : PACMachine (bitLength u) m) [Nonempty (Fin k)]
    (w : Wire (Fin (population u)) (Fin (k/2)) (Fin (padLength u k)) (Fin (bitLength u)))
    (S : Book c u k) : Search K u k :=
  decoder w A.ν A.eval A.train S (probes u k)

def ReductionAt (u k m r : ℕ) (ε : ℝ) :=
  ∃ (hk : 32 ≤ k) (_I : Nonempty (Fin k))
    (_J : Nonempty (Weight (Fin (population u)) k))
    (w : Wire (Fin (population u)) (Fin (k/2)) (Fin (padLength u k)) (Fin (bitLength u)))
    (S : Book c u k),
    ∀ A : PACMachine (bitLength u) m, A.good r ε →
      1/2 < averageRecovery c hk (decodingRun c A w S) ∨ noticeable u m

theorem reduce_at (hu : 512 ≤ u) (hk : 32 ≤ k) (hk' : k ≤ 8*u) (hm : 0 < m)
    {ε : ℝ} (hr : juntaSize k ≤ r) (he : ε ≤ 1/2^(juntaSize k+4)) :
    ReductionAt c u k m r ε := by
  letI hI : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  letI hJ : Nonempty (Weight (Fin (population u)) k) := weight_inhabited
    (by rw [Fintype.card_fin]; exact hk'.trans (population_size u))
  obtain ⟨w⟩ := wiring hk'
  obtain ⟨S⟩ := available_book c hu hk'
  refine ⟨hk,hI,hJ,w,S,fun A hA => ?_⟩
  exact decoding_21 c hu hk hk' w A.ν A.eval A.train S hm (PACMachine.weaken (A := A) hA hr he) (probe_cap u k)

end Juntas.Decoding
