import LeanPapers.LowRankCuts.BinarySpectralBoostBounds

/-! Arithmetic admissibility of each actual spectral boosting round. -/

namespace LeanPapers.LowRankCuts

def spectralBoostScoreExponent (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) (M : ℕ) : ℕ :=
  M * spectralBoostGrowthBits n R ε cfg

def spectralBoostWordBits (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) (M : ℕ) : ℕ :=
  spectralBoostScoreExponent n R ε cfg M + spectralBoostGrowthBits n R ε cfg + 3

def spectralBoostValidationBits (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) (M : ℕ) : ℕ :=
  2 * spectralBoostScoreExponent n R ε cfg M + spectralWeakFactorBits n R ε + 1

def binarySpectralBoostWidth (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) (M : ℕ) : ℕ :=
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  binaryWeakModelWidth n K (spectralBoostScoreExponent n R ε cfg M + 1)
    (rationalBlockSamples (rationalCovTolerance K)) (rationalBlockSamples (rationalTerminalTolerance d ε)) +
    fractionWidth (fractionWidth (spectralBoostWordBits n R ε cfg M)) +
    (spectralBoostValidationBits n R ε cfg M + unsignedBits cfg.blockSize + 1)

def binarySpectralBoostEvaluationBound (n R : ℕ) (ε : ℚ) (w : ℕ) : ℕ :=
  binaryTerminalScoreGateBound n (rationalSweepWidth (n + 1) R ε) w

def binarySpectralBoostWeakTrainingBound (n R : ℕ) (ε : ℚ) (M w : ℕ) : ℕ :=
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let G := binarySpectralBoostEvaluationBound n R ε w
  binaryWeakModelGateBound n K w (rationalBlockSamples (rationalCovTolerance K))
    (realPrefixBlocks n K) (rationalBlockSamples (rationalTerminalTolerance d ε)) (sweepConfidenceBlocks d)
    (M * binaryScoreMoveGateBound w G + 2 * registerOperationGateBound w)

theorem spectralBoostWidth_update {n R : ℕ} {ε : ℚ} {cfg : RationalBoostParameters} {M w : ℕ}
    (hw : binarySpectralBoostWidth n R ε cfg M ≤ w) :
    fractionWidth (fractionWidth (spectralBoostWordBits n R ε cfg M)) ≤ w := by
  dsimp only [binarySpectralBoostWidth] at hw
  omega

theorem spectralBoostWordBits_two (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) (M : ℕ) :
    2 ≤ spectralBoostWordBits n R ε cfg M := by unfold spectralBoostWordBits; omega

theorem spectralBoostStepWordFits (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters) (M : ℕ)
    (hsmall : |cfg.step| ≤ 1) : RationalWordFits (spectralBoostWordBits n R ε cfg M) cfg.step := by
  have hden : 0 < (cfg.step.den : ℤ) := by exact_mod_cast cfg.step.den_pos
  have hc : ClearsDenominator cfg.step.den cfg.step := ClearsDenominator.of_div hden.ne'
    (by simpa only using (Rat.num_div_den cfg.step).symm)
  have hcap : (cfg.step.den : ℤ) ≤ (2 : ℤ) ^ unsignedBits cfg.step.den := by
    exact_mod_cast (unsignedBits_spec cfg.step.den).le
  have h := rationalEncodingBound_of_common_den hden hcap hc (b := 0)
    (by simpa only [pow_zero] using hsmall)
  have hp : unsignedBits cfg.step.den + 1 ≤ spectralBoostWordBits n R ε cfg M := by
    unfold spectralBoostWordBits spectralBoostGrowthBits
    omega
  exact h.wordFits_of_le hp (by simpa only [Nat.add_zero] using hp)

private theorem spectralBoostValidation_clears {n R M : ℕ} {ε : ℚ} (cfg : RationalBoostParameters)
    (order : Equiv.Perm (Fin (n + 1))) (a g₀ : Cube (Fin (n + 1)) → ℚ)
    (draw : Samples (RationalSweepSeed n R ε) cfg.weakCalls)
    (move : RationalScoreMove (Cube (Fin (n + 1)))) {e : ℤ} (he : 0 < e)
    (hcap : e ≤ (2 : ℤ) ^ spectralBoostScoreExponent n R ε cfg M)
    (hgc : ∀ x, ClearsDenominator (e * 2) (g₀ x)) (hgmag : ∀ x, |g₀ x| ≤ 1)
    (hmem : move ∈ rationalBoostCandidates cfg (rationalSpectralWeak n R ε order) g₀ draw) :
    ∃ D : ℤ, 0 < D ∧ D ≤ (2 : ℤ) ^ spectralBoostValidationBits n R ε cfg M ∧ ∀ x,
      ClearsDenominator D (g₀ x * move.direction a x) ∧ |g₀ x * move.direction a x| ≤ 1 := by
  let W := rationalWeakDenFactorBound n R ε
  let Z := spectralBoostScoreExponent n R ε cfg M
  let F := spectralWeakFactorBits n R ε
  have hW : W ≤ (2 : ℤ) ^ F := rationalWeakDenFactorBound_bits n R ε
  have hrc : e * 2 ≤ (2 : ℤ) ^ (Z + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hcap (by decide)
  unfold rationalBoostCandidates at hmem
  obtain ⟨t, ht, htc, hdir, hmag⟩ :
      ∃ t : ℤ, 0 < t ∧ t ≤ W ∧ (∀ x, ClearsDenominator (e * t) (move.direction a x)) ∧
        (∀ x, |move.direction a x| ≤ 1) := by
    rcases List.mem_cons.mp hmem with hc | hc
    · have hW' : 1 ≤ W := by have : 0 < W := rationalWeakDenFactorBound_pos n R ε; omega
      refine ⟨1, by decide, hW', ?_, ?_⟩
      · intro x
        rw [hc]
        change ClearsDenominator (e * 1) (-(if 0 ≤ a x then (1 : ℚ) else -1))
        split
        · exact (ClearsDenominator.one _).neg
        · simpa only [neg_neg] using ClearsDenominator.one (e * 1)
      · intro x
        rw [hc]
        change |-(if 0 ≤ a x then (1 : ℚ) else -1)| ≤ 1
        split <;> norm_num
    · obtain ⟨score, hscore, hse⟩ := List.mem_map.mp hc
      have hmember (a : ℕ) (seeds : Samples (RationalSweepSeed n R ε) a)
          (hs : score ∈ sampleValues (rationalSpectralWeak n R ε order g₀) a seeds) :
          ∃ seed, rationalSpectralWeak n R ε order g₀ seed = score := by
        induction a with
        | zero => simp [sampleValues] at hs
        | succ a ih =>
          change score ∈ rationalSpectralWeak n R ε order g₀ seeds.1 ::
            sampleValues (rationalSpectralWeak n R ε order g₀) a seeds.2 at hs
          rcases List.mem_cons.mp hs with hh | hh
          · exact ⟨seeds.1, hh.symm⟩
          · exact ih seeds.2 hh
      obtain ⟨seed, rfl⟩ := hmember cfg.weakCalls draw hscore
      obtain ⟨t, ht, htc, hdir⟩ := rationalSpectralWeak_relative_den n R ε order e g₀ hgc seed
      rw [← hse]
      exact ⟨t, ht, htc, hdir, rationalSpectralWeak_abs_le_one n R ε order g₀ seed⟩
  refine ⟨(e * 2) * (e * t), by positivity, ?_, fun x => ?_⟩
  · unfold spectralBoostValidationBits
    change (e * 2) * (e * t) ≤ (2 : ℤ) ^ (2 * Z + F + 1)
    rw [show 2 * Z + F + 1 = (Z + 1) + (Z + F) by omega, pow_add, pow_add (2 : ℤ) Z F]
    exact mul_le_mul hrc (mul_le_mul hcap (htc.trans hW) ht.le (by positivity)) (by positivity) (by positivity)
  · refine ⟨(hgc x).mul (hdir x), ?_⟩
    rw [abs_mul, ← one_mul (1 : ℚ)]
    exact mul_le_mul (hgmag x) (hmag x) (abs_nonneg _) (by decide)

private theorem rationalSpectralWeak_fits_of_caps {n R : ℕ} {ε : ℚ}
    (order : Equiv.Perm (Fin (n + 1))) (g₀ : Cube (Fin (n + 1)) → ℚ)
    (seed : RationalSweepSeed n R ε) {e : ℤ} (he : 0 < e) {Z F p : ℕ}
    (hcap : e ≤ (2 : ℤ) ^ Z) (hfactor : rationalWeakDenFactorBound n R ε ≤ (2 : ℤ) ^ F)
    (hp : Z + F + 1 ≤ p) (hgc : ∀ x, ClearsDenominator (e * 2) (g₀ x))
    (x : Cube (Fin (n + 1))) : RationalWordFits p (rationalSpectralWeak n R ε order g₀ seed x) := by
  obtain ⟨d', hd', hd'c, hdc⟩ := rationalSpectralWeak_relative_den n R ε order e g₀ hgc seed
  have hcoef : e * d' ≤ (2 : ℤ) ^ (Z + F) := calc
    e * d' ≤ (2 : ℤ) ^ Z * (2 : ℤ) ^ F :=
      mul_le_mul hcap (hd'c.trans hfactor) hd'.le (pow_nonneg (by decide) _)
    _ = _ := (pow_add _ _ _).symm
  have hm : |rationalSpectralWeak n R ε order g₀ seed x| ≤ (2 : ℚ) ^ (0 : ℕ) := by
    simpa only [pow_zero] using rationalSpectralWeak_abs_le_one n R ε order g₀ seed x
  have hb := rationalEncodingBound_of_common_den (mul_pos he hd') hcoef (hdc x) hm
  exact hb.wordFits_of_le hp (by simpa only [Nat.add_zero] using hp)

private theorem spectralBoostWeak_fits {n R M : ℕ} {ε : ℚ} (cfg : RationalBoostParameters)
    (order : Equiv.Perm (Fin (n + 1))) (g₀ : Cube (Fin (n + 1)) → ℚ)
    (seed : RationalSweepSeed n R ε) {e : ℤ} (he : 0 < e)
    (hcap : e ≤ (2 : ℤ) ^ spectralBoostScoreExponent n R ε cfg M)
    (hgc : ∀ x, ClearsDenominator (e * 2) (g₀ x)) (x : Cube (Fin (n + 1))) :
    RationalWordFits (spectralBoostWordBits n R ε cfg M) (rationalSpectralWeak n R ε order g₀ seed x) := by
  let Z := spectralBoostScoreExponent n R ε cfg M
  let F := spectralWeakFactorBits n R ε
  have hp : Z + F + 1 ≤ spectralBoostWordBits n R ε cfg M :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.le_add_left F (unsignedBits cfg.step.den)) Z)
      (show 1 ≤ (3 : ℕ) by decide)
  exact rationalSpectralWeak_fits_of_caps order g₀ seed he hcap (rationalWeakDenFactorBound_bits n R ε) hp hgc x

private theorem spectralBoostWeak_ready {n R M w : ℕ} {ε : ℚ} (cfg : RationalBoostParameters)
    (order : Equiv.Perm (Fin (n + 1))) (residual : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n + 1)) → ℚ) (seed : RationalSweepSeed n R ε)
    (hw : binarySpectralBoostWidth n R ε cfg M ≤ w) {e : ℤ} (he : 0 < e)
    (hcap : e ≤ (2 : ℤ) ^ spectralBoostScoreExponent n R ε cfg M)
    (hgc : ∀ x, ClearsDenominator (e * 2) (g₀ x)) (hgmag : ∀ x, |g₀ x| ≤ 1)
    (hres : ∀ x, (residual x).value.Valid ∧ (residual x).value.interpret = g₀ x ∧
      (residual x).gates ≤ M * binaryScoreMoveGateBound w (binarySpectralBoostEvaluationBound n R ε w) +
        2 * registerOperationGateBound w) :
    ∃ out, (binarySpectralWeakModel n R ε order residual seed).value = some out ∧
      (binarySpectralWeakModel n R ε order residual seed).gates ≤ binarySpectralBoostWeakTrainingBound n R ε M w ∧
      ∀ x, (out x).value.Valid ∧ (out x).value.interpret = rationalSpectralWeak n R ε order g₀ seed x ∧
        RationalWordFits (spectralBoostWordBits n R ε cfg M) (out x).value.interpret ∧
        (out x).gates ≤ binarySpectralBoostEvaluationBound n R ε w := by
  let K := rationalSweepWidth (n + 1) R ε
  let D := rationalSweepTerminalDim n R ε
  let Z := spectralBoostScoreExponent n R ε cfg M
  have hrc : e * 2 ≤ (2 : ℤ) ^ (Z + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hcap (by decide)
  have hwWeak : binaryWeakModelWidth n K (Z + 1) (rationalBlockSamples (rationalCovTolerance K))
      (rationalBlockSamples (rationalTerminalTolerance D ε)) ≤ w := by
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hw)
  obtain ⟨out, ho, hb, hpred⟩ := binarySpectralWeakModel_spec (w := w) (u := Z + 1)
    (G := M * binaryScoreMoveGateBound w (binarySpectralBoostEvaluationBound n R ε w) +
      2 * registerOperationGateBound w) n R ε order residual g₀
    (fun x => ⟨(hres x).1, (hres x).2.1⟩) hgmag (fun x => (hres x).2.2) seed
    (mul_pos he (by decide)) hrc hgc hwWeak
  refine ⟨out, ho, hb, fun x => ⟨(hpred x).1, (hpred x).2.1, ?_, (hpred x).2.2⟩⟩
  rw [(hpred x).2.1]
  exact spectralBoostWeak_fits cfg order g₀ seed he hcap hgc x

set_option maxRecDepth 12000 in
theorem spectralBoostReady {n R M w : ℕ} {ε : ℚ} (cfg : RationalBoostParameters)
    (order : Equiv.Perm (Fin (n + 1))) (η : BinaryFraction w) (f : Cube (Fin (n + 1)) → BinaryFraction w)
    (s : BinaryBoostState (Cube (Fin (n + 1))) w)
    (d : RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg)
    (hw : binarySpectralBoostWidth n R ε cfg M ≤ w)
    (hη : η.Valid) (hηe : η.interpret = cfg.step) (hηsmall : |cfg.step| ≤ 1) (hb : 0 < cfg.blockSize)
    (hf : ∀ x, (f x).Valid ∧ ((f x).interpret = 1 ∨ (f x).interpret = -1)) (hlen : s.program.length ≤ M)
    (hm : ∀ m ∈ s.program, m.Fits (spectralBoostWordBits n R ε cfg M) (binarySpectralBoostEvaluationBound n R ε w))
    (hscores : ∀ suffix, suffix <:+ s.program → ∀ x,
      RationalWordFits (spectralBoostWordBits n R ε cfg M)
        (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x))
    {e : ℤ} (he : 0 < e) (hcap : e ≤ (2 : ℤ) ^ spectralBoostScoreExponent n R ε cfg M)
    (ha : ∀ x, ClearsDenominator e (evaluateRationalScore cfg.step s.erase.program x)) :
    BinaryBoostReady cfg (binarySpectralWeakModel n R ε order) (rationalSpectralWeak n R ε order) η f s d
      (spectralBoostWordBits n R ε cfg M) (spectralBoostValidationBits n R ε cfg M)
      (binarySpectralBoostWeakTrainingBound n R ε M w) (binarySpectralBoostEvaluationBound n R ε w) := by
  let p := spectralBoostWordBits n R ε cfg M
  let B := binarySpectralBoostWeakTrainingBound n R ε M w
  let G := binarySpectralBoostEvaluationBound n R ε w
  let a := evaluateRationalScore cfg.step s.erase.program
  let g₀ := rationalResidual (fun x => (f x).interpret) a
  let residual := binaryBoostResidual η s.program f
  have hwp := spectralBoostWidth_update hw
  have hp := spectralBoostWordBits_two n R ε cfg M
  have hηp : RationalWordFits p η.interpret := hηe.symm ▸ spectralBoostStepWordFits n R ε cfg M hηsmall
  have hwv : spectralBoostValidationBits n R ε cfg M + unsignedBits cfg.blockSize + 1 ≤ w := by
    dsimp only [binarySpectralBoostWidth] at hw
    omega
  have hf1 : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  have hlabels (x : Cube (Fin (n + 1))) : (f x).Valid ∧ RationalWordFits p (f x).interpret := by
    refine ⟨(hf x).1, ?_⟩
    rcases (hf x).2 with hx | hx
    · exact hx ▸ hf1.mono hp
    · exact hx ▸ hf1.negate_value.mono hp
  have hfmag (x : Cube (Fin (n + 1))) : |(f x).interpret| ≤ 1 := by
    rcases (hf x).2 with hx | hx <;> rw [hx] <;> norm_num
  have hgc (x : Cube (Fin (n + 1))) : ClearsDenominator (e * 2) (g₀ x) := by
    have hf' : ClearsDenominator e (f x).interpret := by
      rcases (hf x).2 with hh | hh
      · exact hh ▸ ClearsDenominator.one e
      · exact hh ▸ (ClearsDenominator.one e).neg
    change ClearsDenominator (e * 2) (((f x).interpret - a x) / 2)
    rw [sub_eq_add_neg]
    exact (hf'.add (ha x).neg).div_int 2
  have hgmag (x : Cube (Fin (n + 1))) : |g₀ x| ≤ 1 :=
    rationalResidual_abs_le_one _ _ x (hfmag x) (evaluateRationalScore_abs_le_one _ _ x)
  have hres (x : Cube (Fin (n + 1))) :
      (residual x).value.Valid ∧ (residual x).value.interpret = g₀ x ∧
        (residual x).gates ≤ M * binaryScoreMoveGateBound w G + 2 * registerOperationGateBound w := by
    obtain ⟨hv, he', hgr⟩ := binaryBoostResidual_spec η hη hηp hp hwp s.program hm hscores
      f x (hlabels x).1 (hlabels x).2
    rw [hηe] at he'
    exact ⟨hv, he', hgr.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _)⟩
  have htrain (seed : RationalSweepSeed n R ε) :=
    spectralBoostWeak_ready cfg order residual g₀ seed hw he hcap hgc hgmag hres
  refine ⟨hη, hηe, hηp, hp, hwp, hwv, hb, hlabels, hm, hscores, htrain, ?_⟩
  rw [hηe]
  dsimp only
  intro m hv
  obtain ⟨hmap, _, _, _⟩ := binaryBoostCandidates_spec (binarySpectralWeakModel n R ε order)
    (rationalSpectralWeak n R ε order g₀) residual cfg.weakCalls d.1 p B G htrain
  have hmem : m.erase ∈ ((binaryBoostCandidates (binarySpectralWeakModel n R ε order)
      residual cfg.weakCalls d.1).value.map BinaryScoreMove.erase) := List.mem_map.mpr ⟨m, hv, rfl⟩
  rw [hmap] at hmem
  exact spectralBoostValidation_clears cfg order a g₀ d.1 m.erase he hcap hgc hgmag hmem

end LeanPapers.LowRankCuts
