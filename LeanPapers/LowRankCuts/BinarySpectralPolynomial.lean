import LeanPapers.LowRankCuts.BinarySpectralSize

/-! Polynomial Boolean-gate bounds for full spectral training and prediction. -/

namespace LeanPapers.LowRankCuts

private theorem registerOperationGateBound_mono {u v : ℕ} (h : u ≤ v) :
    registerOperationGateBound u ≤ registerOperationGateBound v := by
  simp only [registerOperationGateBound, wideOperationGateBound, binaryStoreOverhead, binaryEuclidStepGates,
    fractionWidth]
  gcongr

private theorem registerInstructionGateBound_mono {u v : ℕ} (h : u ≤ v) :
    registerInstructionGateBound u ≤ registerInstructionGateBound v := by
  simp only [registerInstructionGateBound, registerOperationGateBound, wideOperationGateBound,
    binaryStoreOverhead, binaryEuclidStepGates, fractionWidth]
  gcongr

private theorem binaryComparisonGateBound_mono {u v : ℕ} (h : u ≤ v) :
    binaryComparisonGateBound u ≤ binaryComparisonGateBound v := by
  unfold binaryComparisonGateBound fractionWidth
  gcongr

private theorem binaryTerminalScoreGateBound_mono_words {n K u v : ℕ} (h : u ≤ v) :
    binaryTerminalScoreGateBound n K u ≤ binaryTerminalScoreGateBound n K v := by
  have ho := registerOperationGateBound_mono h
  have hi := registerInstructionGateBound_mono h
  have hc := binaryComparisonGateBound_mono h
  unfold binaryTerminalScoreGateBound prefixFeatureLevelGateBound
  gcongr

private theorem binaryScoreMoveGateBound_mono_words {u v G G' : ℕ} (hw : u ≤ v) (hG : G ≤ G') :
    binaryScoreMoveGateBound u G ≤ binaryScoreMoveGateBound v G' := by
  have ho := registerOperationGateBound_mono hw
  have hc := binaryComparisonGateBound_mono hw
  unfold binaryScoreMoveGateBound binaryBoostUpdateGateBound
  gcongr

private theorem binaryWeakModelGateBound_mono_inputs {n K u v c d m b G G' : ℕ}
    (hw : u ≤ v) (hG : G ≤ G') :
    binaryWeakModelGateBound n K u c d m b G ≤ binaryWeakModelGateBound n K v c d m b G' := by
  have ho := registerOperationGateBound_mono hw
  have hi := registerInstructionGateBound_mono hw
  have hc := binaryComparisonGateBound_mono hw
  simp only [binaryWeakModelGateBound, binaryPrefixSweepLevelGateBound, binaryCovarianceDrawGateBound,
    binaryTerminalDrawGateBound, binaryMedianSampledWorkGateBound, prefixFeatureLevelGateBound,
    binaryJacobiUpdateGateBound, binaryJacobiRoundGateBound, binaryJacobiCoefficientsGateBound,
    binaryJacobiParameterGateBound, binaryJacobiStopGateBound, binaryBisectionGateBound]
  gcongr

private theorem binaryBoostSelectionGateBound_mono_inputs
    {cfg cfg' : RationalBoostParameters} {M M' u v B B' G G' : ℕ}
    (ha : cfg.weakCalls ≤ cfg'.weakCalls) (hv : cfg.blockSize ≤ cfg'.blockSize) (hb : cfg.blocks ≤ cfg'.blocks)
    (hM : M ≤ M') (hw : u ≤ v) (hB : B ≤ B') (hG : G ≤ G') :
    binaryBoostSelectionGateBound cfg M u B G ≤ binaryBoostSelectionGateBound cfg' M' v B' G' := by
  have ho := registerOperationGateBound_mono hw
  have hi := registerInstructionGateBound_mono hw
  have hc := binaryComparisonGateBound_mono hw
  have hm := binaryScoreMoveGateBound_mono_words hw hG
  unfold binaryBoostSelectionGateBound binaryMedianSampledWorkGateBound binaryValidationSampleBound
  gcongr

def polynomialSpectralBoostEvalGates (n R L e : ℕ) : ℕ :=
  let K := widthBound (n + 1) R L
  let w := polynomialSpectralBoostWidth n R L e
  let G := binaryTerminalScoreGateBound n K w
  boostRoundsBound L * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1

def polynomialSpectralBoostTrainGates (n R L e : ℕ) : ℕ :=
  let K := widthBound (n + 1) R L
  let w := polynomialSpectralBoostWidth n R L e
  let M := boostRoundsBound L
  let A := weakCallsBound M
  let V := validationSamplesBound L
  let B := validationBlocksBound M A
  let G := binaryTerminalScoreGateBound n K w
  let W := binaryWeakModelGateBound n K w (covarianceSamplesBound K)
    (sweepBlocksBound (n * (2 * K) ^ 2)) (terminalSamplesBound (2 * K) L) (sweepBlocksBound (2 * K))
    (M * binaryScoreMoveGateBound w G + 2 * registerOperationGateBound w)
  M * (A * W + registerOperationGateBound w + (A + 1) *
    (binaryMedianSampledWorkGateBound w V B (binaryValidationSampleBound M w G) + binaryComparisonGateBound w + 1))

theorem binarySpectralBoostGateBounds_le_poly (n : ℕ) {R R' : ℕ} (hR : R ≤ R')
    {ε : ℚ} (hε : 0 < ε) {L e : ℕ} (hL : ε⁻¹ ≤ (L : ℚ)) (he : rationalInputDenBits ε ≤ e) :
    let cfg := rationalTrainingParameters ε
    let M := rationalTrainingRounds ε
    let w := binarySpectralBoostWidth n R ε cfg M
    let B := binarySpectralBoostWeakTrainingBound n R ε M w
    let G := binarySpectralBoostEvaluationBound n R ε w
    M * binaryBoostSelectionGateBound cfg M w B G ≤ polynomialSpectralBoostTrainGates n R' L e ∧
      M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 ≤
        polynomialSpectralBoostEvalGates n R' L e := by
  let cfg := rationalTrainingParameters ε
  let M := rationalTrainingRounds ε
  let w := binarySpectralBoostWidth n R ε cfg M
  let B := binarySpectralBoostWeakTrainingBound n R ε M w
  let G := binarySpectralBoostEvaluationBound n R ε w
  let K := widthBound (n + 1) R' L
  let W := polynomialSpectralBoostWidth n R' L e
  let C := covarianceSamplesBound K
  let D := sweepBlocksBound (n * (2 * K) ^ 2)
  let T := terminalSamplesBound (2 * K) L
  let S := sweepBlocksBound (2 * K)
  let M' := boostRoundsBound L
  let A := weakCallsBound M'
  let cfg' : RationalBoostParameters := ⟨0, A, validationSamplesBound L, validationBlocksBound M' A⟩
  let G' := binaryTerminalScoreGateBound n K W
  let P := M' * binaryScoreMoveGateBound W G' + 2 * registerOperationGateBound W
  let B' := binaryWeakModelGateBound n K W C D T S P
  have hwidthR : widthBound (n + 1) R L ≤ K := by unfold K widthBound; gcongr
  have hw : w ≤ W :=
    (binarySpectralBoostWidth_le_poly n R hε hL he).trans (polynomialSpectralBoostWidth_mono_rank hR)
  let k := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  have hk : k ≤ K := (rationalSweepWidth_polynomial _ _ hε L hL).trans hwidthR
  have hd : d ≤ 2 * K := (rationalSweepTerminalDim_le n R ε).trans (Nat.mul_le_mul_left 2 hk)
  have hM : M ≤ M' := rationalTrainingRounds_polynomial hε L hL
  have ha : cfg.weakCalls ≤ cfg'.weakCalls := by
    refine (rationalTrainingWeakCalls_polynomial ε).trans ?_
    change weakCallsBound M ≤ A
    unfold A weakCallsBound
    gcongr
  have hv : cfg.blockSize ≤ cfg'.blockSize := rationalTrainingBlockSize_polynomial hε L hL
  have hb : cfg.blocks ≤ cfg'.blocks := by
    refine (rationalTrainingBlocks_polynomial ε).trans ?_
    change validationBlocksBound M cfg.weakCalls ≤ validationBlocksBound M' A
    unfold validationBlocksBound
    have ha' : cfg.weakCalls ≤ A := ha
    gcongr
  have hC : rationalBlockSamples (rationalCovTolerance k) ≤ C := by
    apply (rationalCovarianceSamples_polynomial k).trans
    unfold C covarianceSamplesBound
    gcongr
  have hD : realPrefixBlocks n k ≤ D := by
    apply (sweepConfidenceBlocks_polynomial _).trans
    unfold D sweepBlocksBound
    gcongr
  have hT : rationalBlockSamples (rationalTerminalTolerance d ε) ≤ T := by
    apply (rationalTerminalSamples_polynomial d hε L hL).trans
    unfold T terminalSamplesBound
    gcongr
  have hS : sweepConfidenceBlocks d ≤ S := by
    apply (sweepConfidenceBlocks_polynomial d).trans
    unfold S sweepBlocksBound
    gcongr
  have hG : G ≤ G' := (binaryTerminalScoreGateBound_mono hk).trans (binaryTerminalScoreGateBound_mono_words hw)
  have hMove := binaryScoreMoveGateBound_mono_words hw hG
  have hP : M * binaryScoreMoveGateBound w G + 2 * registerOperationGateBound w ≤ P :=
    Nat.add_le_add (Nat.mul_le_mul hM hMove) (Nat.mul_le_mul_left 2 (registerOperationGateBound_mono hw))
  have hB : B ≤ B' := (binaryWeakModelGateBound_mono hk hC hD hT hS).trans (binaryWeakModelGateBound_mono_inputs hw hP)
  change M * binaryBoostSelectionGateBound cfg M w B G ≤ _ ∧
    M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 ≤ _
  exact ⟨Nat.mul_le_mul hM (binaryBoostSelectionGateBound_mono_inputs ha hv hb hM hw hB hG),
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hM hMove) (binaryComparisonGateBound_mono hw)) 1⟩

def polynomialHalfspaceTrainGates (n L e : ℕ) : ℕ :=
  polynomialSpectralBoostTrainGates n (widthBound (n + 1) 1 L) L e

def polynomialHalfspaceEvalGates (n L e : ℕ) : ℕ :=
  polynomialSpectralBoostEvalGates n (widthBound (n + 1) 1 L) L e

theorem binaryHalfspaceTraining_probability_and_polynomial_gates {n : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1))) (f : Cube (Fin (n + 1)) → Bool) :
    let R := rationalHalfspaceRank (n + 1) ε
    let cfg := rationalTrainingParameters ε
    let M := rationalTrainingRounds ε
    let L := inverseAccuracy ε
    let e := rationalInputDenBits ε
    let labels := rationalBit ∘ f
    2 / 3 ≤ eventMass (fun draws : RationalTrainingTape n R ε =>
      let model := binarySpectralPredict n R ε order f cfg M draws
      signedError (realCast labels) (realCast (fun x => (model.value x).value.interpret)) ≤
        sInf (signedError (realCast labels) '' halfspaceClass (n + 1)) + (ε : ℝ) ∧
      model.gates ≤ polynomialHalfspaceTrainGates n L e ∧
      ∀ x, (model.value x).value.Valid ∧ (model.value x).gates ≤ polynomialHalfspaceEvalGates n L e) := by
  let R := rationalHalfspaceRank (n + 1) ε
  let L := inverseAccuracy ε
  let e := rationalInputDenBits ε
  have hR : R ≤ widthBound (n + 1) 1 L := rationalHalfspaceRank_bound _ (Nat.succ_pos _) hε
  obtain ⟨htrain, heval⟩ := binarySpectralBoostGateBounds_le_poly n hR hε (inverseAccuracy_le ε)
    (show rationalInputDenBits ε ≤ e from le_rfl)
  refine (binaryHalfspaceTraining_probability_and_gates hε hε' order f).trans (eventMass_mono ?_)
  intro seed hs
  refine ⟨hs.1, hs.2.1.trans htrain, ?_⟩
  exact fun x => ⟨(hs.2.2 x).1, (hs.2.2 x).2.trans heval⟩

end LeanPapers.LowRankCuts
