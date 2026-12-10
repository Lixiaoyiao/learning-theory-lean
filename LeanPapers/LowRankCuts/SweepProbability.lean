import LeanPapers.LowRankCuts.CertifiedSweep
import LeanPapers.LowRankCuts.TerminalEstimation
import LeanPapers.LowRankCuts.ConfiguredBoosting

/-!
Completing a sampled prefix sweep with an independent final coefficient pool.
Good prefix traces are certified by the actual estimates and retained bases.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

noncomputable section

structure PrefixSweepRun (n d : ℕ) where
  projection : ℕ → Cube (Fin n) → ℝ
  basis : Fin d → Cube (Fin n) → ℝ

def PrefixSweepRun.Valid {n d : ℕ} (order : Equiv.Perm (Fin n)) (K : ℕ)
    (g : Cube (Fin n) → ℝ) (run : PrefixSweepRun n d) : Prop :=
  run.projection 0 = g ∧
    (∀ j (hj : j < n - 1),
      let e := sweepPrefixEquiv order j hj
      run.projection j = run.projection (j + 1) ∨
      ∃ c : CovarianceCutCertificate (g ∘ e) K, ∀ u,
        run.projection j (e u) - run.projection (j + 1) (e u) =
          discardedComponent (g ∘ e) c.basis c.retained u) ∧
    UniformON run.basis ∧ run.projection (n - 1) = orthogonalExpansion g run.basis

def finalizesPrefixSweep {n d : ℕ} {Seed : Type*}
    (prefixRun : (Cube (Fin n) → ℝ) → Seed → PrefixSweepRun n d) (m b : ℕ) :
    WeakSearch (Cube (Fin n)) (Seed × Samples (Samples (Cube (Fin n)) m) b) :=
  fun g seeds x =>
    let basis := (prefixRun g seeds.1).basis
    let co := terminalMedian g basis m b seeds.2
    clip ((∑ i, co i * basis i x) / 2)

theorem finalizePrefixSweep_bounded {n d : ℕ} {Seed : Type*}
    (prefixRun : (Cube (Fin n) → ℝ) → Seed → PrefixSweepRun n d) (m b : ℕ)
    (g : Cube (Fin n) → ℝ) (seeds : Seed × Samples (Samples (Cube (Fin n)) m) b) :
    IsBounded (finalizesPrefixSweep prefixRun m b g seeds) :=
  fun _ => abs_clip_le_one _

/-- Combined failure bound for the prefix event and actual coefficient median
on a fresh cube sample pool. -/
theorem finalized_prefixSweep_failure_bound {n d R K : ℕ} {Seed : Type*}
    [Fintype Seed] [Nonempty Seed] (hn : 0 < n) (hK : 0 < K)
    (order : Equiv.Perm (Fin n))
    (prefixRun : (Cube (Fin n) → ℝ) → Seed → PrefixSweepRun n d)
    (g v : Cube (Fin n) → ℝ) (hg : IsBounded g)
    {B γ : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hv : l2Norm v ≤ B) (hedge : γ ≤ correlation g v)
    (hsize : 256 * (n : ℝ) ^ 2 * (R : ℝ) * (B + 1) ^ 2 ≤ (K : ℝ) * γ ^ 2)
    (hvrank : HasLowRankCuts order v R (γ / (16 * (n : ℝ))))
    {δ : ℝ} (hprefix : eventMass (fun seed => ¬(prefixRun g seed).Valid order K g) ≤ δ)
    {m b : ℕ} (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hblock : 64 / t ^ 2 ≤ (m : ℝ)) (hε : (d : ℝ) * (t / 2) ^ 2 ≤ (γ ^ 2 / (64 * B ^ 2)) ^ 2) :
    eventMass (fun seeds => correlation g (finalizesPrefixSweep prefixRun m b g seeds) <
      γ ^ 2 / (64 * B ^ 2)) ≤ δ + (d : ℝ) * (19 / 32 : ℝ) ^ b := by
  let badPrefix (seed : Seed) := ¬(prefixRun g seed).Valid order K g
  let badTerminal (s : Seed × Samples (Samples (Cube (Fin n)) m) b) :=
    (prefixRun g s.1).Valid order K g ∧
    (d : ℝ) * (t / 2) ^ 2 <
      ∑ i, (correlation g ((prefixRun g s.1).basis i) - terminalMedian g (prefixRun g s.1).basis m b s.2 i) ^ 2
  have hsub :
      eventMass (fun seeds => correlation g (finalizesPrefixSweep prefixRun m b g seeds) <
          γ ^ 2 / (64 * B ^ 2)) ≤ eventMass (fun s => badPrefix s.1 ∨ badTerminal s) := by
    apply eventMass_mono
    intro s h
    by_cases hp : (prefixRun g s.1).Valid order K g
    · right
      refine ⟨hp, ?_⟩
      by_contra ht'
      obtain ⟨hfirst, hcuts, hφ, hlast⟩ := hp
      have hc := (le_of_not_gt ht').trans hε
      have hgood := weak_prediction_of_covariance_run hn hK order g v hg hB hγ hγ' hv hedge
        hsize hvrank (prefixRun g s.1).projection hfirst hcuts (prefixRun g s.1).basis hφ hlast
        (terminalMedian g (prefixRun g s.1).basis m b s.2) hc
      exact (not_lt.mpr hgood.2) h
    · exact Or.inl hp
  have hPrefix : eventMass (fun s : Seed × Samples (Samples (Cube (Fin n)) m) b =>
      badPrefix s.1) ≤ δ := by
    rw [eventMass_prod_condition]
    have he : (fun seed => eventMass (fun _ : Samples (Samples (Cube (Fin n)) m) b =>
        badPrefix seed)) = indicator badPrefix := by
      funext seed
      exact average_const (Ω := Samples (Samples (Cube (Fin n)) m) b) _
    rw [he]
    exact hprefix
  have hTerminal : eventMass badTerminal ≤ (d : ℝ) * (19 / 32 : ℝ) ^ b := by
    rw [eventMass_prod_condition, ← average_const (Ω := Seed) ((d : ℝ) * (19 / 32 : ℝ) ^ b)]
    apply average_mono
    intro seed
    by_cases h : (prefixRun g seed).Valid order K g
    · have hh := terminalMedian_confidence g hg (prefixRun g seed).basis h.2.2.1 hm hb ht hblock
      simpa [badTerminal, h] using hh
    · have hz : indicator (fun z => badTerminal (seed, z)) =
          (fun _ : Samples (Samples (Cube (Fin n)) m) b => 0) := by
        funext z
        simp [indicator, badTerminal, h]
      unfold eventMass
      rw [hz, average_const]
      positivity
  exact hsub.trans ((eventMass_or_le _ _).trans (add_le_add hPrefix hTerminal))

/-- The probability claim of Theorem 1.1 with the construction of valid
prefix traces and the numerical resource bound still supplied separately. -/
theorem halfspaces_from_prefixSweep {n d K : ℕ} {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (hn : 0 < n) (hK : 0 < K) (order : Equiv.Perm (Fin n)) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 2)
    (prefixRun : (Cube (Fin n) → ℝ) → Seed → PrefixSweepRun n d)
    (hwidth : 1024 * (n : ℝ) ^ 2 * (↑(⌈4 / (ε / (128 * (n : ℝ))) ^ 2⌉₊ + 1) : ℝ) ≤
      (K : ℝ) * (ε / 8) ^ 2)
    (hprefix : ∀ g, IsBounded g → eventMass (fun seed => ¬(prefixRun g seed).Valid order K g) ≤ 1 / 8)
    {m b : ℕ} (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hblock : 64 / t ^ 2 ≤ (m : ℝ))
    (haccuracy : (d : ℝ) * (t / 2) ^ 2 ≤ ((ε / 8) ^ 2 / 64) ^ 2)
    (hterminal : (d : ℝ) * (19 / 32 : ℝ) ^ b ≤ 1 / 8)
    (f : Cube (Fin n) → ℝ) (hf : IsSigned f) :
    let η := agnosticBoostStep ε
    let cfg := logarithmicBoostParameters η
    2 / 3 ≤ eventMass (fun draws =>
      signedError f (boostPredict cfg (finalizesPrefixSweep prefixRun m b) f (boostCap η) draws) ≤
        sInf (signedError f '' halfspaceClass n) + ε) := by
  apply halfspaces_boost_probability hn order hε hε' (finalizesPrefixSweep prefixRun m b)
    (fun g seeds _ => finalizePrefixSweep_bounded prefixRun m b g seeds) f hf
  intro g hg h
  obtain ⟨v, hv, hrank, hedge⟩ := h
  let γ := ε / 8
  let R := ⌈4 / (ε / (128 * (n : ℝ))) ^ 2⌉₊ + 1
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ' : γ ≤ 1 := by dsimp [γ]; linarith
  have hvn : l2Norm v ≤ 1 := by
    have hsq (x : Cube (Fin n)) : v x ^ 2 = 1 := by
      rcases hv x with h|h <;> norm_num [h]
    simp [l2Norm, l2Sq, hsq, average_const]
  have hr : HasLowRankCuts order v R (γ / (16 * (n : ℝ))) := by
    have he : γ / (16 * (n : ℝ)) = ε / (128 * (n : ℝ)) := by
      dsimp [γ]
      rw [div_div]
      congr 1
      ring
    rw [he]
    exact hrank
  have hsize : 256 * (n : ℝ) ^ 2 * (R : ℝ) * (1 + 1) ^ 2 ≤ (K : ℝ) * γ ^ 2 := by
    change 256 * (n : ℝ) ^ 2 * (R : ℝ) * (1 + 1) ^ 2 ≤ (K : ℝ) * γ ^ 2
    have he : 256 * (n : ℝ) ^ 2 * (R : ℝ) * (1 + 1) ^ 2 = 1024 * (n : ℝ) ^ 2 * (R : ℝ) := by ring
    rw [he]
    exact hwidth
  have hacc : (d : ℝ) * (t / 2) ^ 2 ≤ (γ ^ 2 / (64 * 1 ^ 2)) ^ 2 := by
    simpa only [one_pow, mul_one] using haccuracy
  have hp := finalized_prefixSweep_failure_bound hn hK order prefixRun g v hg
    (by norm_num : (0 : ℝ) < 1) hγ hγ' hvn hedge hsize hr (hprefix g hg) hm hb ht hblock hacc
  simp only [one_pow, mul_one] at hp
  linarith

end

end LeanPapers.LowRankCuts
