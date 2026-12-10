import LeanPapers.LowRankCuts.SampledPrefixProbability

/-!
Exact real spectral version of the randomized learner. This verifies
probability and excess error for the generated run. It uses exact real
diagonalization, without a finite-precision or bit-complexity claim.
-/

namespace LeanPapers.LowRankCuts

noncomputable section

def realSweepWidth (n R : ℕ) (ε : ℝ) : ℕ :=
  ⌈1024 * (n : ℝ) ^ 2 * (R : ℝ) / (ε / 8) ^ 2⌉₊ + 1

def realCovTolerance (K : ℕ) : ℝ := 1 / (100 * (K : ℝ) ^ 2)

def blockSamples (t : ℝ) : ℕ := ⌈64 / t ^ 2⌉₊ + 1

theorem blockSamples_pos (t : ℝ) : 0 < blockSamples t := by
  unfold blockSamples
  omega

theorem blockSamples_le (t : ℝ) : 64 / t ^ 2 ≤ (blockSamples t : ℝ) := by
  have h : 64 / t ^ 2 ≤ (⌈64 / t ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  unfold blockSamples
  push_cast
  linarith

def sweepConfidenceBlocks (a : ℕ) : ℕ := 2 * (Nat.log 2 (8 * (a + 1)) + 1)

theorem sweepConfidenceBlocks_pos (a : ℕ) : 0 < sweepConfidenceBlocks a := by
  unfold sweepConfidenceBlocks
  omega

theorem sweepConfidenceBlocks_budget (a : ℕ) :
    (a : ℝ) * (19 / 32 : ℝ) ^ sweepConfidenceBlocks a ≤ 1 / 8 := by
  have hh := geometric_failure_at_logarithmic_count (p := (19 / 32 : ℝ) ^ 2)
    (by norm_num) (by norm_num) (show 0 < 8 * (a + 1) by positivity)
  unfold sweepConfidenceBlocks
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg a)).trans ?_
  push_cast
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < ((a : ℝ) + 1) := by positivity
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

def realTerminalTolerance (d : ℕ) (ε : ℝ) : ℝ :=
  ((ε / 8) ^ 2 / 64) / ((d : ℝ) + 1)

theorem realTerminalTolerance_budget (d : ℕ) (ε : ℝ) :
    (d : ℝ) * (realTerminalTolerance d ε / 2) ^ 2 ≤ ((ε / 8) ^ 2 / 64) ^ 2 := by
  let β := (ε / 8) ^ 2 / 64
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hz : 0 < ((d : ℝ) + 1) := by positivity
  have hb : ((d : ℝ) / (4 * ((d : ℝ) + 1) ^ 2)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (d : ℝ)]
  have he : (d : ℝ) * (realTerminalTolerance d ε / 2) ^ 2 =
      β ^ 2 * ((d : ℝ) / (4 * ((d : ℝ) + 1) ^ 2)) := by
    dsimp [realTerminalTolerance, β]
    field_simp
    ring
  rw [he]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (sq_nonneg β)

def realPrefixBlocks (n K : ℕ) : ℕ := sweepConfidenceBlocks (n * (2 * K) ^ 2)

def realSweepTerminalDim (n R : ℕ) (ε : ℝ) : ℕ :=
  2 * retainedDimension (realSweepWidth (n + 1) R ε) n

abbrev RealSweepSeed (n R : ℕ) (ε : ℝ) :=
  let K := realSweepWidth (n + 1) R ε
  let d := realSweepTerminalDim n R ε
  PrefixTape (n + 1) (blockSamples (realCovTolerance K)) (realPrefixBlocks n K) n ×
    Samples (Samples (Cube (Fin (n + 1))) (blockSamples (realTerminalTolerance d ε)))
      (sweepConfidenceBlocks d)

def realSpectralWeak (n R : ℕ) (ε : ℝ) (order : Equiv.Perm (Fin (n + 1))) :
    WeakSearch (Cube (Fin (n + 1))) (RealSweepSeed n R ε) :=
  let K := realSweepWidth (n + 1) R ε
  let d := realSweepTerminalDim n R ε
  finalizesPrefixSweep
    (generatedPrefixRun n K (blockSamples (realCovTolerance K)) (realPrefixBlocks n K) order)
    (blockSamples (realTerminalTolerance d ε)) (sweepConfidenceBlocks d)

theorem realSpectralWeak_failure {n R : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1)))
    (g c : Cube (Fin (n + 1)) → ℝ) (hg : IsBounded g) (hc : IsSigned c)
    (hcuts : HasLowRankCuts order c R (ε / (128 * ((n + 1 : ℕ) : ℝ))))
    (hedge : ε / 8 ≤ correlation g c) :
    eventMass (fun seed => correlation g (realSpectralWeak n R ε order g seed) < (ε / 8) ^ 2 / 64) ≤ 1 / 4 := by
  let γ := ε / 8
  let K := realSweepWidth (n + 1) R ε
  let d := realSweepTerminalDim n R ε
  let t := realTerminalTolerance d ε
  let u := realCovTolerance K
  have hK : 0 < K := by dsimp [K, realSweepWidth]; omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ' : γ ≤ 1 := by dsimp [γ]; linarith
  have ht : 0 < t := by dsimp [t, realTerminalTolerance]; positivity
  have hu : 0 < u := by dsimp [u, realCovTolerance]; positivity
  have hv : l2Norm c ≤ 1 := by
    have hsq (z : Cube (Fin (n + 1))) : c z ^ 2 = 1 := by
      rcases hc z with h|h <;> norm_num [h]
    simp [l2Norm, l2Sq, hsq, average_const]
  have hwidth :
      256 * ((n + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) * (1 + 1) ^ 2 ≤ (K : ℝ) * γ ^ 2 := by
    have h := Nat.le_ceil (1024 * ((n + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) / γ ^ 2)
    have h' : (↑⌈1024 * ((n + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) / γ ^ 2⌉₊ : ℝ) ≤ K := by
      dsimp [K, realSweepWidth, γ]
      push_cast
      linarith
    have hmul := (div_le_iff₀ (show 0 < γ ^ 2 by positivity)).mp (h.trans h')
    nlinarith
  have hpref :
      eventMass (fun z => ¬(generatedPrefixRun n K (blockSamples u) (realPrefixBlocks n K) order
        g z).Valid order K g) ≤ 1 / 8 := by
    have h := generatedPrefixRun_failure_bound n K (blockSamples u) (realPrefixBlocks n K)
      hK order g hg (blockSamples_pos u) (sweepConfidenceBlocks_pos _) hu (blockSamples_le u) le_rfl
    have hh := sweepConfidenceBlocks_budget (n * (2 * K) ^ 2)
    push_cast at hh
    exact h.trans (by simpa only [realPrefixBlocks, mul_assoc] using hh)
  have hc' : HasLowRankCuts order c R (γ / (16 * ((n + 1 : ℕ) : ℝ))) := by
    have h : γ / (16 * ((n + 1 : ℕ) : ℝ)) = ε / (128 * ((n + 1 : ℕ) : ℝ)) := by
      dsimp [γ]
      rw [div_div]
      congr 1
      ring
    rwa [h]
  have haccuracy : (d : ℝ) * (t / 2) ^ 2 ≤ (γ ^ 2 / (64 * 1 ^ 2)) ^ 2 := by
    simpa only [one_pow, mul_one] using realTerminalTolerance_budget d ε
  have h := finalized_prefixSweep_failure_bound (Nat.succ_pos n) hK order
    (generatedPrefixRun n K (blockSamples u) (realPrefixBlocks n K) order)
    g c hg (by norm_num : (0 : ℝ) < 1) hγ hγ' hv hedge hwidth hc' hpref
    (blockSamples_pos t) (sweepConfidenceBlocks_pos d) ht (blockSamples_le t) haccuracy
  simp only [one_pow, mul_one] at h
  have hterminal := sweepConfidenceBlocks_budget d
  change (↑(2 * retainedDimension K n) : ℝ) * (19 / 32 : ℝ) ^ sweepConfidenceBlocks d ≤ 1 / 8 at hterminal
  exact h.trans (by linarith)

def realSpectralPredict (n R : ℕ) (ε : ℝ) (order : Equiv.Perm (Fin (n + 1)))
    (f : Cube (Fin (n + 1)) → ℝ)
    (draws : Samples (BoostRound (Cube (Fin (n + 1))) (RealSweepSeed n R ε)
      (logarithmicBoostParameters (agnosticBoostStep ε))) (boostCap (agnosticBoostStep ε))) :
    Cube (Fin (n + 1)) → ℝ :=
  boostPredict (logarithmicBoostParameters (agnosticBoostStep ε))
    (realSpectralWeak n R ε order) f (boostCap (agnosticBoostStep ε)) draws

/-- The finite probability and error guarantee of Theorem 2.2, with exact
real diagonalization used in the prefix sweep. -/
theorem realSpectral_agnostic_probability {n R : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1)))
    (C : Set (Cube (Fin (n + 1)) → ℝ)) (hnonempty : C.Nonempty)
    (f : Cube (Fin (n + 1)) → ℝ) (hf : IsSigned f)
    (hC : ∀ c ∈ C, IsSigned c ∧ HasLowRankCuts order c R (ε / (128 * ((n + 1 : ℕ) : ℝ)))) :
    2 / 3 ≤ eventMass (fun draws =>
      signedError f (realSpectralPredict n R ε order f draws) ≤ sInf (signedError f '' C) + ε) := by
  refine agnosticBoost_finite_probability (realSpectralWeak n R ε order)
    (fun _ _ _ => finalizePrefixSweep_bounded _ _ _ _ _) C
    (fun c hc => (hC c hc).1.isBounded) hnonempty f hf.isBounded hε hε' ?_
  intro g hg he
  obtain ⟨c, hc, hedge⟩ := he
  exact realSpectralWeak_failure hε hε' order g c hg (hC c hc).1 (hC c hc).2 hedge

/-- The finite probability and error guarantee of Theorem 1.1 in the exact
real spectral model. -/
theorem realSpectral_halfspaces_probability {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1))) (f : Cube (Fin (n + 1)) → ℝ) (hf : IsSigned f) :
    2 / 3 ≤ eventMass (fun draws =>
      signedError f (realSpectralPredict n (⌈4 / (ε / (128 * ((n + 1 : ℕ) : ℝ))) ^ 2⌉₊ + 1)
        ε order f draws) ≤ sInf (signedError f '' halfspaceClass (n + 1)) + ε) := by
  have hnonempty : (halfspaceClass (n + 1)).Nonempty :=
    ⟨halfspace (fun _ => 0) 0, _, 0, rfl⟩
  apply realSpectral_agnostic_probability hε hε' order _ hnonempty f hf
  intro c hc
  obtain ⟨w, θ, rfl⟩ := hc
  refine ⟨signed_isSigned _, halfspace_lowRankCuts order w θ _ ?_⟩
  positivity

end

end LeanPapers.LowRankCuts

