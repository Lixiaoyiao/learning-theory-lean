import LeanPapers.LowRankCuts.BinaryDNFWeakStage
import LeanPapers.LowRankCuts.BinaryBoostRun

/-! Exact DNF boosting schedules and bounds for their binary weak calls. -/

namespace LeanPapers.LowRankCuts

abbrev DNFStageTape (n rank a m b graphSamples : ℕ) (sweepε : ℚ) :=
  (EnergyTape (Fin (n + 1)) graphSamples × EnergyTape (Fin (n + 1)) graphSamples) ×
    (Samples ((Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) a ×
      Samples (Samples (Cube (Fin (n + 1))) m) b)

def binaryDNFWeakOracleOn {n rank a m b graphSamples w : ℕ} (s r k : ℕ) (γ sweepε δ : ℚ) :
    BinaryWeakSearch (Cube (Fin (n + 1))) (DNFStageTape n rank a m b graphSamples sweepε) w :=
  fun g z =>
    let out := binaryDNFScoreFromTapes s r k γ sweepε δ g z.1 z.2.1 z.2.2
    ⟨some out.value, out.gates⟩

def rationalDNFWeakOracleOn {n rank a m b graphSamples : ℕ} (s r k : ℕ) (γ sweepε δ : ℚ) :
    RationalWeakSearch (Cube (Fin (n + 1))) (DNFStageTape n rank a m b graphSamples sweepε) :=
  fun g z => rationalDNFScoreFromTapes s r k γ sweepε δ g z.1 z.2.1 z.2.2

def rationalWordBits (x : ℚ) : ℕ := unsignedBits x.num.natAbs + unsignedBits x.den

theorem rationalWordBits_spec (x : ℚ) : RationalWordFits (rationalWordBits x) x :=
  ⟨(unsignedBits_spec x.num.natAbs).trans_le
      (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _)),
    (unsignedBits_spec x.den).trans_le (pow_le_pow_right₀ (by decide) (Nat.le_add_left _ _))⟩

def dnfBoostGrowthBits (n rank : ℕ) (sweepε : ℚ) (cfg : RationalBoostParameters) : ℕ :=
  unsignedBits cfg.step.den + spectralWeakFactorBits n rank sweepε

def dnfBoostScoreExponent (n rank : ℕ) (sweepε : ℚ) (cfg : RationalBoostParameters) (M : ℕ) : ℕ :=
  M * dnfBoostGrowthBits n rank sweepε cfg

def dnfBoostWordBits (n rank : ℕ) (sweepε : ℚ) (cfg : RationalBoostParameters) (M : ℕ) : ℕ :=
  dnfBoostScoreExponent n rank sweepε cfg M + dnfBoostGrowthBits n rank sweepε cfg + 3

def dnfBoostValidationBits (n rank : ℕ) (sweepε : ℚ) (cfg : RationalBoostParameters) (M : ℕ) : ℕ :=
  2 * dnfBoostScoreExponent n rank sweepε cfg M + spectralWeakFactorBits n rank sweepε + 1

def binaryDNFBoostWidth (n rank m graphSamples s r k : ℕ) (γ sweepε δ : ℚ) (cfg : RationalBoostParameters)
    (M : ℕ) : ℕ :=
  binaryDNFStageWidth n rank m graphSamples (dnfBoostScoreExponent n rank sweepε cfg M)
    (rationalCommonDNFGraphParamBits (n + 1) s r k γ (rationalWordBits γ)) (rationalWordBits (3 * δ / 4)) sweepε +
  fractionWidth (fractionWidth (dnfBoostWordBits n rank sweepε cfg M)) +
    (dnfBoostValidationBits n rank sweepε cfg M + unsignedBits cfg.blockSize + 1)

def binaryDNFBoostEvaluationBound (n rank : ℕ) (sweepε : ℚ) (w : ℕ) : ℕ :=
  binaryTerminalScoreGateBound n (rationalSweepWidth (n + 1) rank sweepε) w

def binaryDNFBoostWeakTrainingBound (n rank a m b graphSamples M w : ℕ) (sweepε : ℚ) : ℕ :=
  let G := binaryDNFBoostEvaluationBound n rank sweepε w
  binaryDNFStageGateBound n rank a m b graphSamples w
    (M * binaryScoreMoveGateBound w G + 2 * registerOperationGateBound w) sweepε

theorem dnfBoostStepWordFits (n rank : ℕ) (sweepε : ℚ) (cfg : RationalBoostParameters) (M : ℕ)
    (hsmall : |cfg.step| ≤ 1) : RationalWordFits (dnfBoostWordBits n rank sweepε cfg M) cfg.step :=
  spectralBoostStepWordFits n rank sweepε cfg M hsmall

theorem rationalDNFBoostStep_den {n rank a m b graphSamples : ℕ} (s r k : ℕ) (γ sweepε δ : ℚ)
    (cfg : RationalBoostParameters) (f : Cube (Fin (n + 1)) → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (st : RationalBoostState (Cube (Fin (n + 1))))
    (draw : RationalBoostRound (Cube (Fin (n + 1))) (DNFStageTape n rank a m b graphSamples sweepε) cfg)
    {e : ℤ} {Q : ℕ} (he : 0 < e) (hcap : e ≤ (2 : ℤ) ^ Q)
    (ha : ∀ x, ClearsDenominator e (evaluateRationalScore cfg.step st.program x)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ (2 : ℤ) ^ (Q + dnfBoostGrowthBits n rank sweepε cfg) ∧
      ∀ x, ClearsDenominator d (evaluateRationalScore cfg.step
        (rationalBoostStep cfg (rationalDNFWeakOracleOn s r k γ sweepε δ) f st draw).program x) := by
  have hden : 0 < (cfg.step.den : ℤ) := by exact_mod_cast cfg.step.den_pos
  have hc : ClearsDenominator cfg.step.den cfg.step := ClearsDenominator.of_div hden.ne'
    (by simpa only using (Rat.num_div_den cfg.step).symm)
  have hW := rationalWeakDenFactorBound_pos n rank sweepε
  obtain ⟨d, hd, hb, hnext⟩ := rationalBoostStep_score_common_den cfg
    (rationalDNFWeakOracleOn s r k γ sweepε δ) f st draw he hden hW hc hf ha
    (fun g hgc seed => rationalDNFScoreFromTapes_relative_den s r k γ sweepε δ g seed.1 seed.2.1 seed.2.2 e hgc)
  have hstep : (cfg.step.den : ℤ) ≤ (2 : ℤ) ^ unsignedBits cfg.step.den := by
    exact_mod_cast (unsignedBits_spec cfg.step.den).le
  refine ⟨d, hd, hb.trans ?_, hnext⟩
  rw [dnfBoostGrowthBits, pow_add, pow_add]
  exact mul_le_mul hcap (mul_le_mul hstep (rationalWeakDenFactorBound_bits n rank sweepε) hW.le (by positivity))
    (mul_nonneg hden.le hW.le) (by positivity)

theorem rationalDNFWeakOracleOn_abs_le_one {n rank a m b graphSamples : ℕ} (s r k : ℕ) (γ sweepε δ : ℚ)
    (g : Cube (Fin (n + 1)) → ℚ) (seed : DNFStageTape n rank a m b graphSamples sweepε) (x : Cube (Fin (n + 1))) :
    |rationalDNFWeakOracleOn s r k γ sweepε δ g seed x| ≤ 1 := by
  have h : IsBounded (realCast (rationalDNFWeakOracleOn s r k γ sweepε δ g seed)) := by
    unfold rationalDNFWeakOracleOn rationalDNFScoreFromTapes rationalDNFWeakFromBags
    apply rationalValidatedTrials_bounded
    intro t y
    rw [realCast_apply]
    exact_mod_cast rationalSpectralWeak_abs_le_one n rank sweepε
      (executableBagOrder (rationalCommonDNFBags (n + 1) s r k γ g seed.1)
        (Finset.univ.filter (fun v => t.1 v = true))).symm g t.2 y
  have hx := h x
  rw [realCast_apply] at hx
  exact_mod_cast hx

end LeanPapers.LowRankCuts
