import LeanPapers.LowRankCuts.BinaryBoostRun

/-! Shared denominator bounds for the binary spectral booster's arithmetic. -/

namespace LeanPapers.LowRankCuts

def spectralWeakFactorBits (n R : ℕ) (ε : ℚ) : ℕ :=
  let K := rationalSweepWidth (n + 1) R ε
  let t := rationalBlockSamples (rationalTerminalTolerance (rationalSweepTerminalDim n R ε) ε)
  2 + 2 * (n * jacobiDenominatorBits (2 * K) K) + unsignedBits t

theorem rationalWeakDenFactorBound_pos (n R : ℕ) (ε : ℚ) : 0 < rationalWeakDenFactorBound n R ε := by
  let K := rationalSweepWidth (n + 1) R ε
  have hp (j : ℕ) : 0 < rationalPrefixDenBound K j := by
    induction j with
    | zero => change (0 : ℤ) < 1; decide
    | succ j ih =>
      apply mul_pos ih
      obtain ⟨D, hD, hDc, _⟩ := rationalRetainedColumns_common_den
        (0 : Matrix (Fin (2 * retainedDimension K j)) (Fin (2 * retainedDimension K j)) ℚ) K
      exact hD.trans_le hDc
  have ht : 0 < (rationalBlockSamples (rationalTerminalTolerance (rationalSweepTerminalDim n R ε) ε) : ℤ) := by
    exact_mod_cast rationalBlockSamples_pos _
  exact mul_pos (mul_pos (by decide) (pow_pos (hp n) 2)) ht

theorem rationalWeakDenFactorBound_bits (n R : ℕ) (ε : ℚ) :
    rationalWeakDenFactorBound n R ε ≤ (2 : ℤ) ^ spectralWeakFactorBits n R ε := by
  let K := rationalSweepWidth (n + 1) R ε
  let t := rationalBlockSamples (rationalTerminalTolerance (rationalSweepTerminalDim n R ε) ε)
  have hK : 0 < K := by unfold K rationalSweepWidth; omega
  have hp : 0 ≤ rationalPrefixDenBound K n := rationalPrefixDenBound_nonneg K n
  have h := rationalPrefixDenBound_polynomial hK n
  have ht : (t : ℤ) ≤ (2 : ℤ) ^ unsignedBits t := by exact_mod_cast (unsignedBits_spec t).le
  have h₂ := pow_le_pow_left₀ hp h 2
  change 4 * (rationalPrefixDenBound K n) ^ 2 * (t : ℤ) ≤ _
  unfold spectralWeakFactorBits
  rw [pow_add, pow_add, Nat.mul_comm 2 (n * jacobiDenominatorBits (2 * K) K), pow_mul]
  have h4 : (4 : ℤ) * rationalPrefixDenBound K n ^ 2 ≤
      2 ^ 2 * ((2 : ℤ) ^ (n * jacobiDenominatorBits (2 * K) K)) ^ 2 := by
    simpa only [show (2 : ℤ) ^ 2 = 4 by decide] using
      mul_le_mul_of_nonneg_left h₂ (by decide : (0 : ℤ) ≤ 4)
  exact mul_le_mul h4 ht (by positivity) (by positivity)

theorem rationalSpectralWeak_relative_den (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (e : ℤ) (g : Cube (Fin (n + 1)) → ℚ) (hg : ∀ x, ClearsDenominator (e * 2) (g x))
    (seed : RationalSweepSeed n R ε) :
    ∃ d : ℤ, 0 < d ∧ d ≤ rationalWeakDenFactorBound n R ε ∧
      ∀ x, ClearsDenominator (e * d) (rationalSpectralWeak n R ε order g seed x) := by
  let K := rationalSweepWidth (n + 1) R ε
  let t := rationalBlockSamples (rationalTerminalTolerance (rationalSweepTerminalDim n R ε) ε)
  obtain ⟨d, hd, hcap, hpred⟩ := rationalTerminalFinalize_common_den (K := K) order g seed (e * 2) hg
  have ht : 0 < (t : ℤ) := by exact_mod_cast rationalBlockSamples_pos _
  refine ⟨4 * d ^ 2 * t, by positivity, ?_, fun x => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hcap 2)
      (by decide : (0 : ℤ) ≤ 4)) ht.le
  · rw [show e * (4 * d ^ 2 * t) = e * 2 * d ^ 2 * t * 2 by ring]
    exact hpred x

theorem rationalClip_abs_le_one (a : ℚ) : |rationalClip a| ≤ 1 := by
  unfold rationalClip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem evaluateRationalScore_abs_le_one {Ω : Type*} (η : ℚ)
    (program : List (RationalScoreMove Ω)) (x : Ω) :
    |evaluateRationalScore η program x| ≤ 1 := by
  cases program
  · norm_num [evaluateRationalScore]
  · exact rationalClip_abs_le_one _

theorem rationalSpectralWeak_abs_le_one (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℚ) (seed : RationalSweepSeed n R ε) (x : Cube (Fin (n + 1))) :
    |rationalSpectralWeak n R ε order g seed x| ≤ 1 := rationalClip_abs_le_one _

theorem rationalResidual_abs_le_one {Ω : Type*} (f a : Ω → ℚ) (x : Ω)
    (hf : |f x| ≤ 1) (ha : |a x| ≤ 1) : |rationalResidual f a x| ≤ 1 := by
  unfold rationalResidual
  rw [abs_div, abs_of_nonneg (by decide : (0 : ℚ) ≤ 2), div_le_iff₀ (by decide : (0 : ℚ) < 2), one_mul]
  rw [sub_eq_add_neg]
  exact ((abs_add_le (f x) (-a x)).trans (by rw [abs_neg]; linarith))

def spectralBoostGrowthBits (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) : ℕ :=
  unsignedBits cfg.step.den + spectralWeakFactorBits n R ε

theorem spectralBoostStep_den {n R : ℕ} (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (cfg : RationalBoostParameters) (f : Cube (Fin (n + 1)) → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (s : RationalBoostState (Cube (Fin (n + 1))))
    (draw : RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg)
    {e : ℤ} {Q : ℕ} (he : 0 < e) (hcap : e ≤ (2 : ℤ) ^ Q)
    (ha : ∀ x, ClearsDenominator e (evaluateRationalScore cfg.step s.program x)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ (2 : ℤ) ^ (Q + spectralBoostGrowthBits n R ε cfg) ∧
      ∀ x, ClearsDenominator d (evaluateRationalScore cfg.step
        (rationalBoostStep cfg (rationalSpectralWeak n R ε order) f s draw).program x) := by
  have hden : 0 < (cfg.step.den : ℤ) := by exact_mod_cast cfg.step.den_pos
  have hc : ClearsDenominator cfg.step.den cfg.step := ClearsDenominator.of_div hden.ne'
    (by simpa only using (Rat.num_div_den cfg.step).symm)
  obtain ⟨d, hd, hb, hnext⟩ := rationalBoostStep_score_common_den cfg (rationalSpectralWeak n R ε order)
    f s draw he hden (rationalWeakDenFactorBound_pos n R ε) hc hf ha
    (rationalSpectralWeak_relative_den n R ε order e)
  have hstep : (cfg.step.den : ℤ) ≤ (2 : ℤ) ^ unsignedBits cfg.step.den := by
    exact_mod_cast (unsignedBits_spec cfg.step.den).le
  refine ⟨d, hd, hb.trans ?_, hnext⟩
  rw [spectralBoostGrowthBits, pow_add, pow_add]
  exact mul_le_mul hcap (mul_le_mul hstep (rationalWeakDenFactorBound_bits n R ε)
    (rationalWeakDenFactorBound_pos n R ε).le (by positivity))
    (mul_nonneg hden.le (rationalWeakDenFactorBound_pos n R ε).le) (by positivity)

end LeanPapers.LowRankCuts
