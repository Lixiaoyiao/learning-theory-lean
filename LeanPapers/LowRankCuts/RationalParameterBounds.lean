import LeanPapers.LowRankCuts.RationalQueries

/-! Explicit polynomial caps for the rational learner's sampling schedule. -/

namespace LeanPapers.LowRankCuts

def inverseAccuracy (ε : ℚ) : ℕ := ⌈ε⁻¹⌉₊

theorem inverseAccuracy_le (ε : ℚ) : ε⁻¹ ≤ (inverseAccuracy ε : ℚ) := Nat.le_ceil _

def widthBound (n R L : ℕ) : ℕ := 65536 * n ^ 2 * R * L ^ 2 + 1

def covarianceSamplesBound (K : ℕ) : ℕ := 640000 * K ^ 4 + 1

def terminalSamplesBound (d L : ℕ) : ℕ := 1073741824 * (d + 1) ^ 2 * L ^ 4 + 1

def boostRoundsBound (L : ℕ) : ℕ := 68719476736 * L ^ 4 + 1

def validationSamplesBound (L : ℕ) : ℕ := 4398046511104 * L ^ 4 + 1

def sweepBlocksBound (a : ℕ) : ℕ := 2 * (8 * (a + 1) + 1)

def weakCallsBound (rounds : ℕ) : ℕ := 6 * rounds + 1

def validationBlocksBound (rounds calls : ℕ) : ℕ := 2 * (6 * rounds * (calls + 1) + 1)

theorem rationalSweepWidth_polynomial (n R : ℕ) {ε : ℚ} (hε : 0 < ε)
    (L : ℕ) (hL : ε⁻¹ ≤ (L : ℚ)) :
    rationalSweepWidth n R ε ≤ widthBound n R L := by
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  push_cast
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hL 2
  have he : 1024 * (n : ℚ) ^ 2 * (R : ℚ) / (ε / 8) ^ 2 =
      65536 * (n : ℚ) ^ 2 * (R : ℚ) * (ε⁻¹) ^ 2 := by
    field_simp [hε.ne']
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem rationalCovarianceSamples_polynomial (K : ℕ) :
    rationalBlockSamples (rationalCovTolerance K) ≤ covarianceSamplesBound K := by
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  push_cast
  by_cases hz : K = 0
  · subst K
    norm_num [rationalCovTolerance]
  · have hk : (K : ℚ) ≠ 0 := by exact_mod_cast hz
    unfold rationalCovTolerance
    field_simp [hk]
    ring_nf
    exact le_rfl

theorem rationalTerminalSamples_polynomial (d : ℕ) {ε : ℚ} (hε : 0 < ε)
    (L : ℕ) (hL : ε⁻¹ ≤ (L : ℚ)) :
    rationalBlockSamples (rationalTerminalTolerance d ε) ≤ terminalSamplesBound d L := by
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  push_cast
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hL 4
  have hd : (d : ℚ) + 1 ≠ 0 := by positivity
  have he : 64 / rationalTerminalTolerance d ε ^ 2 =
      1073741824 * ((d : ℚ) + 1) ^ 2 * (ε⁻¹) ^ 4 := by
    unfold rationalTerminalTolerance
    field_simp [hε.ne', hd]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem rationalTrainingRounds_polynomial {ε : ℚ} (hε : 0 < ε)
    (L : ℕ) (hL : ε⁻¹ ≤ (L : ℚ)) :
    rationalTrainingRounds ε ≤ boostRoundsBound L := by
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  push_cast
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hL 4
  have he : 4 / rationalAgnosticBoostStep ε ^ 2 = 68719476736 * (ε⁻¹) ^ 4 := by
    unfold rationalAgnosticBoostStep
    field_simp [hε.ne']
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem rationalTrainingBlockSize_polynomial {ε : ℚ} (hε : 0 < ε)
    (L : ℕ) (hL : ε⁻¹ ≤ (L : ℚ)) :
    (rationalTrainingParameters ε).blockSize ≤ validationSamplesBound L := by
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  push_cast
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hL 4
  have he : 64 / (rationalAgnosticBoostStep ε / 2) ^ 2 = 4398046511104 * (ε⁻¹) ^ 4 := by
    unfold rationalAgnosticBoostStep
    field_simp [hε.ne']
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem sweepConfidenceBlocks_polynomial (a : ℕ) :
    sweepConfidenceBlocks a ≤ sweepBlocksBound a := by
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.log_le_self _ _) 1)

theorem rationalTrainingWeakCalls_polynomial (ε : ℚ) :
    (rationalTrainingParameters ε).weakCalls ≤ weakCallsBound (rationalTrainingRounds ε) :=
  Nat.add_le_add_right (Nat.log_le_self _ _) 1

theorem rationalTrainingBlocks_polynomial (ε : ℚ) :
    (rationalTrainingParameters ε).blocks ≤
      validationBlocksBound (rationalTrainingRounds ε) (rationalTrainingParameters ε).weakCalls :=
  Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.log_le_self _ _) 1)

theorem rationalSweepTerminalDim_le (n R : ℕ) (ε : ℚ) :
    rationalSweepTerminalDim n R ε ≤ 2 * rationalSweepWidth (n + 1) R ε := by
  apply Nat.mul_le_mul_left
  apply retainedDimension_bound
  unfold rationalSweepWidth
  omega

def weakQueryPoly (n R L : ℕ) : ℕ :=
  let K := widthBound (n + 1) R L
  let d := 2 * K
  2 * n * sweepBlocksBound (n * (2 * K) ^ 2) * covarianceSamplesBound K +
    sweepBlocksBound d * terminalSamplesBound d L

theorem rationalWeakQueryCount_polynomial (n R : ℕ) {ε : ℚ} (hε : 0 < ε)
    (L : ℕ) (hL : ε⁻¹ ≤ (L : ℚ)) :
    realWeakQueryCount n R (ε : ℝ) ≤ weakQueryPoly n R L := by
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let K' := widthBound (n + 1) R L
  have hK : K ≤ K' := rationalSweepWidth_polynomial _ _ hε L hL
  have hd : d ≤ 2 * K' := (rationalSweepTerminalDim_le n R ε).trans (Nat.mul_le_mul_left _ hK)
  have hb : realPrefixBlocks n K ≤ sweepBlocksBound (n * (2 * K') ^ 2) := by
    apply (sweepConfidenceBlocks_polynomial _).trans
    unfold sweepBlocksBound
    gcongr
  have hm : rationalBlockSamples (rationalCovTolerance K) ≤ covarianceSamplesBound K' := by
    apply (rationalCovarianceSamples_polynomial K).trans
    unfold covarianceSamplesBound
    gcongr
  have ht : rationalBlockSamples (rationalTerminalTolerance d ε) ≤ terminalSamplesBound (2 * K') L := by
    apply (rationalTerminalSamples_polynomial d hε L hL).trans
    unfold terminalSamplesBound
    gcongr
  have hb' : sweepConfidenceBlocks d ≤ sweepBlocksBound (2 * K') := by
    apply (sweepConfidenceBlocks_polynomial _).trans
    unfold sweepBlocksBound
    gcongr
  have hcount : realWeakQueryCount n R (ε : ℝ) =
      2 * n * realPrefixBlocks n K * rationalBlockSamples (rationalCovTolerance K) +
        sweepConfidenceBlocks d * rationalBlockSamples (rationalTerminalTolerance d ε) := by
    simp only [realWeakQueryCount, realSweepTerminalDim, K, d, rationalSweepTerminalDim,
      rationalBlockSamples_eq, rationalCovTolerance_cast, rationalTerminalTolerance_cast, rationalSweepWidth_eq]
    ring
  rw [hcount]
  exact add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hm) (Nat.mul_le_mul hb' ht)

def learnerQueryPoly (n R L : ℕ) : ℕ :=
  let M := boostRoundsBound L
  let A := weakCallsBound M
  M * (A * weakQueryPoly n R L + validationBlocksBound M A * validationSamplesBound L)

theorem rationalSpectralQueries_polynomial (n R : ℕ) {ε : ℚ} (hε : 0 < ε)
    (order : Equiv.Perm (Fin (n + 1))) (draws : RationalTrainingTape n R ε) :
    (rationalSpectralQueries n R ε order (rationalTrainingParameters ε)
      (rationalTrainingRounds ε) draws).length ≤ learnerQueryPoly n R (inverseAccuracy ε) := by
  let L := inverseAccuracy ε
  let M := boostRoundsBound L
  let A := weakCallsBound M
  let cfg := rationalTrainingParameters ε
  have hM : rationalTrainingRounds ε ≤ M := rationalTrainingRounds_polynomial hε L (inverseAccuracy_le ε)
  have hA : cfg.weakCalls ≤ A := (rationalTrainingWeakCalls_polynomial ε).trans (by
    unfold A weakCallsBound
    gcongr)
  have hB : cfg.blocks ≤ validationBlocksBound M A := (rationalTrainingBlocks_polynomial ε).trans (by
    unfold validationBlocksBound
    gcongr)
  rw [rationalSpectralQueries_length]
  refine Nat.mul_le_mul hM (Nat.add_le_add ?_ ?_)
  · exact Nat.mul_le_mul hA (rationalWeakQueryCount_polynomial n R hε L (inverseAccuracy_le ε))
  · exact Nat.mul_le_mul hB (rationalTrainingBlockSize_polynomial hε L (inverseAccuracy_le ε))

end LeanPapers.LowRankCuts
