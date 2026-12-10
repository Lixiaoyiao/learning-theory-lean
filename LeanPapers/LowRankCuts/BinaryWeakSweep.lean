import LeanPapers.LowRankCuts.BinaryPrefixSweep
import LeanPapers.LowRankCuts.BinaryTerminalScore

/-! Training and evaluating an exact binary weak model from its sample tape. -/

namespace LeanPapers.LowRankCuts

def binaryWeakModel {n K w c d m b : ℕ} (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))
    (seed : PrefixTape (n + 1) c d n × Samples (Samples (Cube (Fin (n + 1))) m) b) :
    BinaryWork (Option (Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))) :=
  let chain := binarySampledPrefix (K := K) order g n (Nat.le_succ n) seed.1
  match chain.value with
  | none => ⟨none, chain.gates⟩
  | some archive =>
    let score := binaryTerminalModelOn order g archive seed.2
    ⟨some score.value, chain.gates + score.gates⟩

def binaryWeakModelWidth (n K u c m : ℕ) : ℕ :=
  binaryPrefixSweepWidth (n + 1) K u c + binaryTerminalModelWidth n K u m

def binaryWeakModelGateBound (n K w c d m b G : ℕ) : ℕ :=
  n * binaryPrefixSweepLevelGateBound (n + 1) K w c d G +
    (2 * K) * binaryMedianSampledWorkGateBound w m b (binaryTerminalDrawGateBound n K w G)

theorem binaryWeakModel_polynomial {n K w c d m b G : ℕ}
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n + 1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hc : 0 < c) (hm : 0 < m)
    (hgate : ∀ x, (g x).gates ≤ G)
    (seed : PrefixTape (n + 1) c d n × Samples (Samples (Cube (Fin (n + 1))) m) b)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hcap : D ≤ (2 : ℤ) ^ u) (hclear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : binaryWeakModelWidth n K u c m ≤ w) :
    let model := binaryWeakModel (K := K) order g seed
    ∃ score, model.value = some score ∧ model.gates ≤ binaryWeakModelGateBound n K w c d m b G ∧
      ∀ x, (score x).value.Valid ∧ (score x).value.interpret = rationalTerminalFinalize (K := K) order g₀ seed x ∧
        (score x).gates ≤ binaryTerminalScoreGateBound n K w := by
  have hwc : binaryPrefixSweepWidth (n + 1) K u c ≤ w := by unfold binaryWeakModelWidth at hw; omega
  have hwt : binaryTerminalModelWidth n K u m ≤ w := by unfold binaryWeakModelWidth at hw; omega
  obtain ⟨archive, hv, ha, hgates⟩ := binarySampledPrefix_polynomial order g g₀ hG hg hK hc
    hgate hD hcap hclear hwc n (Nat.le_succ n) seed.1
  obtain ⟨hterm, hscore⟩ := binaryTerminalModelOn_polynomial order g g₀ hG hg hK hm
    hgate seed.1 seed.2 hD hcap hclear hwt archive ha
  refine ⟨(binaryTerminalModelOn order g archive seed.2).value, ?_, ?_, ?_⟩
  · simp only [binaryWeakModel, hv]
  · simp only [binaryWeakModel, hv]
    exact Nat.add_le_add hgates hterm
  · simpa only [Prod.mk.eta] using hscore

def binarySpectralWeakModel {w : ℕ} (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w)) (seed : RationalSweepSeed n R ε) :=
  binaryWeakModel (K := rationalSweepWidth (n + 1) R ε) order g seed

theorem binarySpectralWeakModel_spec {w G : ℕ} (n R : ℕ) (ε : ℚ)
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n + 1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hgate : ∀ x, (g x).gates ≤ G) (seed : RationalSweepSeed n R ε)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hcap : D ≤ (2 : ℤ) ^ u) (hclear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : let K := rationalSweepWidth (n + 1) R ε
      let d := rationalSweepTerminalDim n R ε
      binaryWeakModelWidth n K u (rationalBlockSamples (rationalCovTolerance K))
        (rationalBlockSamples (rationalTerminalTolerance d ε)) ≤ w) :
    let K := rationalSweepWidth (n + 1) R ε
    let d := rationalSweepTerminalDim n R ε
    let model := binarySpectralWeakModel n R ε order g seed
    ∃ score, model.value = some score ∧
      model.gates ≤ binaryWeakModelGateBound n K w (rationalBlockSamples (rationalCovTolerance K))
        (realPrefixBlocks n K) (rationalBlockSamples (rationalTerminalTolerance d ε)) (sweepConfidenceBlocks d) G ∧
      ∀ x, (score x).value.Valid ∧ (score x).value.interpret = rationalSpectralWeak n R ε order g₀ seed x ∧
        (score x).gates ≤ binaryTerminalScoreGateBound n K w := by
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  have hK : 0 < K := by unfold K rationalSweepWidth; omega
  exact binaryWeakModel_polynomial order g g₀ hG hg hK (rationalBlockSamples_pos (rationalCovTolerance K))
    (rationalBlockSamples_pos (rationalTerminalTolerance d ε)) hgate seed hD hcap hclear hw

attribute [local gcongr] unsignedBits_mono

theorem binaryWeakModelWidth_mono {n K K' u c c' m m' : ℕ}
    (hK : K ≤ K') (hc : c ≤ c') (hm : m ≤ m') :
    binaryWeakModelWidth n K u c m ≤ binaryWeakModelWidth n K' u c' m' := by
  simp only [binaryWeakModelWidth, binaryPrefixSweepWidth, binaryCovarianceRegisterWidth,
    covarianceDenExponent, binaryJacobiSweepWidthPoly, binaryTerminalModelWidth, binaryTerminalCoefficientWidth,
    binaryTerminalScoreWidth, prefixFeatureRegisterWidth, matrixEntryRegisterWidth, RationalExpression.width,
    fractionWidth, jacobiDenominatorBits, jacobiDepthBound, jacobiRoundsBound]
  gcongr

theorem binaryWeakModelGateBound_mono {n K K' w c c' d d' m m' b b' G : ℕ}
    (hK : K ≤ K') (hc : c ≤ c') (hd : d ≤ d') (hm : m ≤ m') (hb : b ≤ b') :
    binaryWeakModelGateBound n K w c d m b G ≤ binaryWeakModelGateBound n K' w c' d' m' b' G := by
  simp only [binaryWeakModelGateBound, binaryPrefixSweepLevelGateBound, binaryMedianSampledWorkGateBound,
    binaryCovarianceDrawGateBound, binaryTerminalDrawGateBound, prefixFeatureLevelGateBound,
    jacobiRoundsBound, jacobiDepthBound, binaryJacobiUpdateGateBound, binaryJacobiRoundGateBound,
    binaryJacobiStopGateBound, binaryJacobiCoefficientsGateBound, binaryJacobiParameterGateBound]
  gcongr

theorem binaryTerminalScoreGateBound_mono {n K K' w : ℕ} (hK : K ≤ K') :
    binaryTerminalScoreGateBound n K w ≤ binaryTerminalScoreGateBound n K' w := by
  unfold binaryTerminalScoreGateBound prefixFeatureLevelGateBound
  gcongr

def binarySpectralWeakWidthPoly (n R L u : ℕ) : ℕ :=
  let K := widthBound (n + 1) R L
  binaryWeakModelWidth n K u (covarianceSamplesBound K) (terminalSamplesBound (2 * K) L)

def binarySpectralWeakTrainPoly (n R L u G : ℕ) : ℕ :=
  let K := widthBound (n + 1) R L
  let w := binarySpectralWeakWidthPoly n R L u
  binaryWeakModelGateBound n K w (covarianceSamplesBound K) (sweepBlocksBound (n * (2 * K) ^ 2))
    (terminalSamplesBound (2 * K) L) (sweepBlocksBound (2 * K)) G

def binarySpectralWeakEvaluatePoly (n R L u : ℕ) : ℕ :=
  binaryTerminalScoreGateBound n (widthBound (n + 1) R L) (binarySpectralWeakWidthPoly n R L u)

theorem binarySpectralWeakModel_polynomial {G : ℕ} (n R : ℕ) {ε : ℚ} (hε : 0 < ε) (u : ℕ)
    (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → BinaryWork (BinaryFraction (binarySpectralWeakWidthPoly n R (inverseAccuracy ε) u)))
    (g₀ : Cube (Fin (n + 1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hgate : ∀ x, (g x).gates ≤ G) (seed : RationalSweepSeed n R ε)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ u) (hclear : ∀ x, ClearsDenominator D (g₀ x)) :
    let model := binarySpectralWeakModel n R ε order g seed
    ∃ score, model.value = some score ∧ model.gates ≤ binarySpectralWeakTrainPoly n R (inverseAccuracy ε) u G ∧
      ∀ x, (score x).value.Valid ∧ (score x).value.interpret = rationalSpectralWeak n R ε order g₀ seed x ∧
        (score x).gates ≤ binarySpectralWeakEvaluatePoly n R (inverseAccuracy ε) u := by
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let L := inverseAccuracy ε
  let K' := widthBound (n + 1) R L
  have hK : K ≤ K' := rationalSweepWidth_polynomial _ _ hε L (inverseAccuracy_le ε)
  have hd : d ≤ 2 * K' := (rationalSweepTerminalDim_le n R ε).trans (Nat.mul_le_mul_left 2 hK)
  have hc : rationalBlockSamples (rationalCovTolerance K) ≤ covarianceSamplesBound K' := by
    apply (rationalCovarianceSamples_polynomial K).trans
    unfold covarianceSamplesBound
    gcongr
  have hbc : realPrefixBlocks n K ≤ sweepBlocksBound (n * (2 * K') ^ 2) := by
    apply (sweepConfidenceBlocks_polynomial _).trans
    unfold sweepBlocksBound
    gcongr
  have hm : rationalBlockSamples (rationalTerminalTolerance d ε) ≤ terminalSamplesBound (2 * K') L := by
    apply (rationalTerminalSamples_polynomial d hε L (inverseAccuracy_le ε)).trans
    unfold terminalSamplesBound
    gcongr
  have hb : sweepConfidenceBlocks d ≤ sweepBlocksBound (2 * K') := by
    apply (sweepConfidenceBlocks_polynomial d).trans
    unfold sweepBlocksBound
    gcongr
  obtain ⟨score, hs, htrain, heval⟩ := binarySpectralWeakModel_spec n R ε order g g₀ hG hg hgate seed
    hD hcap hclear (binaryWeakModelWidth_mono hK hc hm)
  refine ⟨score, hs, htrain.trans (binaryWeakModelGateBound_mono hK hc hbc hm hb), fun x => ?_⟩
  exact ⟨(heval x).1, (heval x).2.1, (heval x).2.2.trans (binaryTerminalScoreGateBound_mono hK)⟩

end LeanPapers.LowRankCuts
