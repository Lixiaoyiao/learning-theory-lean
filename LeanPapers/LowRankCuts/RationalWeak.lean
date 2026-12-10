import LeanPapers.LowRankCuts.RationalPrefixProbability

/-! The executable weak search with rational parameters and terminal coefficients. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def rationalSweepWidth (n R : ℕ) (ε : ℚ) : ℕ :=
  ⌈1024 * (n : ℚ) ^ 2 * (R : ℚ) / (ε / 8) ^ 2⌉₊ + 1

theorem rationalSweepWidth_eq (n R : ℕ) (ε : ℚ) :
    rationalSweepWidth n R ε = realSweepWidth n R (ε : ℝ) := by
  unfold rationalSweepWidth realSweepWidth
  congr 1
  rw [← ratNatCeil_cast]
  congr 1
  push_cast
  rfl

def rationalCovTolerance (K : ℕ) : ℚ := 1 / (100 * (K : ℚ) ^ 2)

theorem rationalCovTolerance_cast (K : ℕ) :
    (rationalCovTolerance K : ℝ) = realCovTolerance K := by
  unfold rationalCovTolerance realCovTolerance
  push_cast
  rfl

def rationalBlockSamples (t : ℚ) : ℕ := ⌈64 / t ^ 2⌉₊ + 1

theorem rationalBlockSamples_eq (t : ℚ) : rationalBlockSamples t = blockSamples (t : ℝ) := by
  unfold rationalBlockSamples blockSamples
  congr 1
  rw [← ratNatCeil_cast]
  congr 1
  push_cast
  rfl

theorem rationalBlockSamples_pos (t : ℚ) : 0 < rationalBlockSamples t := by
  rw [rationalBlockSamples_eq]
  exact blockSamples_pos _

theorem rationalBlockSamples_le (t : ℚ) :
    64 / (t : ℝ) ^ 2 ≤ (rationalBlockSamples t : ℝ) := by
  rw [rationalBlockSamples_eq]
  exact blockSamples_le _

def rationalTerminalTolerance (d : ℕ) (ε : ℚ) : ℚ :=
  ((ε / 8) ^ 2 / 64) / ((d : ℚ) + 1)

theorem rationalTerminalTolerance_cast (d : ℕ) (ε : ℚ) :
    (rationalTerminalTolerance d ε : ℝ) = realTerminalTolerance d (ε : ℝ) := by
  unfold rationalTerminalTolerance realTerminalTolerance
  push_cast
  rfl

def rationalSweepTerminalDim (n R : ℕ) (ε : ℚ) : ℕ :=
  2 * retainedDimension (rationalSweepWidth (n + 1) R ε) n

abbrev RationalSweepSeed (n R : ℕ) (ε : ℚ) :=
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  PrefixTape (n + 1) (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K) n ×
    Samples (Samples (Cube (Fin (n + 1))) (rationalBlockSamples (rationalTerminalTolerance d ε)))
      (sweepConfidenceBlocks d)

theorem rationalSweepSeed_eq (n R : ℕ) (ε : ℚ) :
    RationalSweepSeed n R ε = RealSweepSeed n R (ε : ℝ) := by
  dsimp only [RationalSweepSeed, RealSweepSeed, rationalSweepTerminalDim, realSweepTerminalDim]
  rw [rationalSweepWidth_eq, rationalBlockSamples_eq, rationalBlockSamples_eq,
    rationalCovTolerance_cast, rationalTerminalTolerance_cast]

def rationalTerminalFinalize {n K m b t s : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (seed : PrefixTape (n + 1) m b n × Samples (Samples (Cube (Fin (n + 1))) t) s) :
    Cube (Fin (n + 1)) → ℚ :=
  let p := sampleRationalPrefix (n + 1) K m b order g n (Nat.le_succ n) seed.1
  let φ := rationalTerminalBasis order p
  let co := Vector.ofFn fun i => rationalMedianOfMeans (fun x => g x * φ i x) t s seed.2
  fun x => rationalClip ((∑ i, co.get i * φ i x) / 2)

theorem rationalTerminalFinalize_cast {n K m b t s : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (seed : PrefixTape (n + 1) m b n × Samples (Samples (Cube (Fin (n + 1))) t) s) :
    realCast (rationalTerminalFinalize (K := K) order g seed) =
      finalizesPrefixSweep (fun _ z => generatedRationalPrefixRun n K m b order g z) t s (realCast g) seed := by
  have hv (v : Fin (2 * retainedDimension K n) → ℚ) (i : Fin (2 * retainedDimension K n)) :
      (Vector.ofFn v).get i = v i := Vector.getElem_ofFn i.isLt
  funext x
  simp only [rationalTerminalFinalize, realCast_apply, rationalClip_cast, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_sum, Rat.cast_mul, hv, rationalMedianOfMeans_cast, finalizesPrefixSweep,
    generatedRationalPrefixRun, terminalMedian]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  congr 1
  funext y
  simp

def rationalSpectralWeak (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (seed : RationalSweepSeed n R ε) : Cube (Fin (n + 1)) → ℚ :=
  rationalTerminalFinalize (K := rationalSweepWidth (n + 1) R ε) order g seed

theorem rationalSpectralWeak_cast (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (seed : RationalSweepSeed n R ε) :
    let K := rationalSweepWidth (n + 1) R ε
    let d := rationalSweepTerminalDim n R ε
    realCast (rationalSpectralWeak n R ε order g seed) =
      finalizesPrefixSweep (fun _ z => generatedRationalPrefixRun n K (rationalBlockSamples
        (rationalCovTolerance K)) (realPrefixBlocks n K) order g z)
        (rationalBlockSamples (rationalTerminalTolerance d ε)) (sweepConfidenceBlocks d) (realCast g) seed :=
  rationalTerminalFinalize_cast order g seed

noncomputable section

theorem rationalSpectralWeak_unitNorm_failure {n R : ℕ} {ε : ℚ} (hε : 0 < (ε : ℝ)) (hε' : (ε : ℝ) ≤ 8)
    (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (c : Cube (Fin (n + 1)) → ℝ)
    (hg : IsBounded (realCast g)) (hv : l2Norm c ≤ 1)
    (hcuts : HasLowRankCuts order c R ((ε : ℝ) / (128 * ((n + 1 : ℕ) : ℝ))))
    (hedge : (ε : ℝ) / 8 ≤ correlation (realCast g) c) :
    eventMass (fun seed => correlation (realCast g) (realCast (rationalSpectralWeak n R ε order g seed)) < ((ε : ℝ) / 8) ^ 2 / 64) ≤ 1 / 4 := by
  let γ := (ε : ℝ) / 8
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let t : ℝ := rationalTerminalTolerance d ε
  let u : ℝ := rationalCovTolerance K
  have hK : 0 < K := by dsimp [K, rationalSweepWidth]; omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ' : γ ≤ 1 := by dsimp [γ]; linarith
  have ht : 0 < t := by
    rw [show t = realTerminalTolerance d (ε : ℝ) from rationalTerminalTolerance_cast d ε]
    unfold realTerminalTolerance
    positivity
  have hu : 0 < u := by
    rw [show u = realCovTolerance K from rationalCovTolerance_cast K]
    unfold realCovTolerance
    positivity
  have hwidth :
      256 * ((n + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) * (1 + 1) ^ 2 ≤ (K : ℝ) * γ ^ 2 := by
    have h := Nat.le_ceil (1024 * ((n + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) / γ ^ 2)
    have h' : (↑⌈1024 * ((n + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) / γ ^ 2⌉₊ : ℝ) ≤ K := by
      rw [show K = realSweepWidth (n + 1) R (ε : ℝ) from rationalSweepWidth_eq _ _ _]
      dsimp [realSweepWidth, γ]
      push_cast
      linarith
    have hmul := (div_le_iff₀ (show 0 < γ ^ 2 by positivity)).mp (h.trans h')
    nlinarith
  have hpref :
      eventMass (fun z => ¬(generatedRationalPrefixRun n K (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K) order
        g z).Valid order K (realCast g)) ≤ 1 / 8 := by
    have h := generatedRationalPrefixRun_failure n K (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K)
      hK order g hg (rationalBlockSamples_pos _) (sweepConfidenceBlocks_pos _) hu
      (rationalBlockSamples_le _) (le_of_eq (rationalCovTolerance_cast K))
    have hh := sweepConfidenceBlocks_budget (n * (2 * K) ^ 2)
    push_cast at hh
    exact h.trans (by simpa only [realPrefixBlocks, mul_assoc] using hh)
  have hc' : HasLowRankCuts order c R (γ / (16 * ((n + 1 : ℕ) : ℝ))) := by
    have h : γ / (16 * ((n + 1 : ℕ) : ℝ)) = (ε : ℝ) / (128 * ((n + 1 : ℕ) : ℝ)) := by
      dsimp [γ]
      rw [div_div]
      congr 1
      ring
    rwa [h]
  have haccuracy : (d : ℝ) * (t / 2) ^ 2 ≤ (γ ^ 2 / (64 * 1 ^ 2)) ^ 2 := by
    rw [show t = realTerminalTolerance d (ε : ℝ) from rationalTerminalTolerance_cast d ε]
    simpa only [one_pow, mul_one] using realTerminalTolerance_budget d (ε : ℝ)
  have h := finalized_prefixSweep_failure_bound (Nat.succ_pos n) hK order
    (fun _ z => generatedRationalPrefixRun n K (rationalBlockSamples (rationalCovTolerance K))
      (realPrefixBlocks n K) order g z)
    (realCast g) c hg (by norm_num : (0 : ℝ) < 1) hγ hγ' hv hedge hwidth hc' hpref
    (rationalBlockSamples_pos (rationalTerminalTolerance d ε)) (sweepConfidenceBlocks_pos d) ht
    (rationalBlockSamples_le (rationalTerminalTolerance d ε)) haccuracy
  simp only [one_pow, mul_one] at h
  have hterminal := sweepConfidenceBlocks_budget d
  change (↑(2 * retainedDimension K n) : ℝ) * (19 / 32 : ℝ) ^ sweepConfidenceBlocks d ≤ 1 / 8 at hterminal
  refine (eventMass_mono (fun seed hs => ?_)).trans (h.trans (by linarith))
  rw [← rationalSpectralWeak_cast]
  exact hs

/-- Signed witnesses are a special case of the executable unit-norm search. -/
theorem rationalSpectralWeak_failure {n R : ℕ} {ε : ℚ} (hε : 0 < (ε : ℝ)) (hε' : (ε : ℝ) < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (c : Cube (Fin (n + 1)) → ℝ)
    (hg : IsBounded (realCast g)) (hc : IsSigned c)
    (hcuts : HasLowRankCuts order c R ((ε : ℝ) / (128 * ((n + 1 : ℕ) : ℝ))))
    (hedge : (ε : ℝ) / 8 ≤ correlation (realCast g) c) :
    eventMass (fun seed => correlation (realCast g) (realCast (rationalSpectralWeak n R ε order g seed)) < ((ε : ℝ) / 8) ^ 2 / 64) ≤ 1 / 4 := by
  apply rationalSpectralWeak_unitNorm_failure hε (by linarith) order g c hg ?_ hcuts hedge
  have hsq (z : Cube (Fin (n + 1))) : c z ^ 2 = 1 := by
    rcases hc z with h|h <;> norm_num [h]
  simp [l2Norm, l2Sq, hsq, average_const]

end
end LeanPapers.LowRankCuts
