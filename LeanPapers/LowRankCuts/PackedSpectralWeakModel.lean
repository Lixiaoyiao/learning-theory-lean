import LeanPapers.LowRankCuts.SerialPackedTerminal

/-! Store the data emitted by the actual spectral weak trainer in a packed predictor. -/

namespace LeanPapers.LowRankCuts

/-- The same coefficient estimator and prefix trainer produce explicit
packed model data, which can be evaluated without retaining the training tape. -/
def binaryTrainPackedWeakModel {n K w c d m b : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    BinaryWork (Option (PackedTerminalModel n (retainedDimension K n) w)) :=
  let prefixRun := binarySampledPrefix (K := K) order g n (Nat.le_succ n) seed.1
  match prefixRun.value with
  | none => ⟨none,prefixRun.gates⟩
  | some archive =>
    let co := binaryTerminalCoefficientsOn order g archive m b seed.2
    ⟨some (PackedTerminalModel.pack archive co.value),prefixRun.gates+co.gates⟩

/-- The packed predictor has the exact score, gate count and scalar
memory guarantees of the binary spectral weak learner on its normal input. -/
theorem binaryTrainPackedWeakModel_spec {n K w c d m b G : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n+1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hc : 0 < c) (hm : 0 < m)
    (hgate : ∀ x, (g x).gates ≤ G)
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hcap : D ≤ (2 : ℤ)^u) (hclear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : binaryWeakModelWidth n K u c m ≤ w) :
    let trained := binaryTrainPackedWeakModel (K := K) order g seed
    ∃ model, trained.value = some model ∧
      trained.gates = (binaryWeakModel (K := K) order g seed).gates ∧
      trained.gates ≤ binaryWeakModelGateBound n K w c d m b G ∧
      model.payloadBits ≤ packedTerminalPayloadBound n K w ∧
      ∀ x, let eval := model.evaluate order x
        eval.arithmetic.value.Valid ∧ eval.arithmetic.value.interpret = rationalTerminalFinalize (K := K) order g₀ seed x ∧
        eval.arithmetic.gates ≤ binaryTerminalScoreGateBound n K w ∧
        eval.readBits ≤ packedTerminalReadsBound n K w ∧ eval.writtenBits ≤ packedTerminalWritesBound n K w ∧
        eval.peakRegisterBits ≤ packedTerminalPeakBound n K w := by
  have hwc : binaryPrefixSweepWidth (n+1) K u c ≤ w := by unfold binaryWeakModelWidth at hw; omega
  have hwt : binaryTerminalModelWidth n K u m ≤ w := by unfold binaryWeakModelWidth at hw; omega
  obtain ⟨archive,hA,hEnc,hAG⟩ := binarySampledPrefix_polynomial order g g₀ hG hg hK hc
    hgate hD hcap hclear hwc n (Nat.le_succ n) seed.1
  obtain ⟨hTG,hPred⟩ := binaryTerminalModelOn_polynomial order g g₀ hG hg hK hm
    hgate seed.1 seed.2 hD hcap hclear hwt archive hEnc
  let co := (binaryTerminalCoefficientsOn order g archive m b seed.2).value
  let model := PackedTerminalModel.pack archive co
  have hBounds := sampleRationalPrefix_mapBounds hK order g₀ n (Nat.le_succ n) seed.1
  refine ⟨model,?_,?_,?_,PackedTerminalModel.pack_payloadBits_le hEnc hBounds hK co,fun x => ?_⟩
  · simp only [binaryTrainPackedWeakModel,hA,model,co]
  · simp only [binaryTrainPackedWeakModel,binaryWeakModel,hA,binaryTerminalModelOn]
  · simp only [binaryTrainPackedWeakModel,hA]
    exact Nat.add_le_add hAG hTG
  · obtain ⟨hEq,hR,hW,hP⟩ := PackedTerminalModel.evaluate_spec hEnc hBounds hK co order x
    rcases hPred x with ⟨hv,he,hgate'⟩
    change (model.evaluate order x).arithmetic = (binaryTerminalModelOn order g archive seed.2).value x at hEq
    dsimp only
    rw [hEq]
    exact ⟨hv,he,hgate',hR,hW,hP⟩

end LeanPapers.LowRankCuts
