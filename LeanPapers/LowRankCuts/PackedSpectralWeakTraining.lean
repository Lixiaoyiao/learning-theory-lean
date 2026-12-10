import LeanPapers.LowRankCuts.PackedSpectralWeakModel
import LeanPapers.LowRankCuts.PackedSpectralTrainingStep

/-! Charge prefix reads during the actual terminal fit and join both training phases. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def packedTerminalFeatureWithAccess {n r w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (archive : PackedPrefixArchive w n r) (i : Fin (2*r)) (x : Cube (Fin (n+1))) :
    BinaryWork (BinaryFraction w) :=
  let a := (fullPrefixEquiv order).symm x
  let prev := archive.evaluate (fun k => a k.castSucc)
  let candidate := packedExpansionRead prev.arithmetic.value a i
  ⟨candidate.value,prev.arithmetic.gates+1+(prev.readBits+prev.writtenBits+candidate.scanned)⟩

def packedTerminalFeatureExtraSteps (n K w : ℕ) : ℕ :=
  n*packedPrefixLevelReads K w+(matrixTapePayload 1 1 w+n*packedPrefixLevelWrites K w)+matrixTapePayload 1 K w

private theorem packedTerminalFeatureWithAccess_extra {n r K P w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) {archive : BinaryPrefixArchive w n r} {chain : PrefixChain n r}
    (ha : archive.Encodes chain) (hb : PrefixMapBounds K P chain) (hK : 0 < K)
    (i : Fin (2*r)) (x : Cube (Fin (n+1))) :
    BinaryWork.Extra (packedTerminalFeatureWithAccess order (PackedPrefixArchive.pack archive) i x)
      (binaryTerminalFeatureOn order archive i x) (packedTerminalFeatureExtraSteps n K w) := by
  let a := (fullPrefixEquiv order).symm x
  let prev := (PackedPrefixArchive.pack archive).evaluate (fun k => a k.castSucc)
  let ordinary := archive.evaluate (fun k => a k.castSucc)
  let y := packedExpansionRead prev.arithmetic.value a i
  obtain ⟨hv,hg,hr,hw,_⟩ := PackedPrefixArchive.evaluate_spec ha hb hK (fun k => a k.castSucc)
  have hValue : prev.arithmetic.value = packBinaryMatrix (fun _ k => ordinary.value.get k) := hv
  have hy : y.value = binaryCandidateFrom ordinary.value a i ∧ y.scanned ≤ matrixTapePayload 1 K w := by
    unfold y
    rw [hValue]
    have h := packedExpansionRead_spec ordinary.value a i
    exact ⟨h.1,h.2.trans (by unfold matrixTapePayload; gcongr; exact hb.rank_le hK)⟩
  refine ⟨hy.1,?_⟩
  change prev.arithmetic.gates+1+(prev.readBits+prev.writtenBits+y.scanned) ≤ ordinary.gates+1+_
  rw [show prev.arithmetic.gates = ordinary.gates from hg]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hr hw) hy.2) _

private theorem packedTerminalProduct_extra {w S : ℕ} {x y other : BinaryWork (BinaryFraction w)}
    (h : BinaryWork.Extra x y S) : BinaryWork.Extra (binaryProductWork other x) (binaryProductWork other y) S := by
  constructor
  · simp only [binaryProductWork,h.value]
  · simp only [binaryProductWork,h.value]
    have h' := h.cost
    omega

private theorem packedTraining_vectorGet {l : ℕ} {T : Type*} (f : Fin l → T) (i : Fin l) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def packedTerminalCoefficientsWithAccess {n r w m b : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w n r)
    (tape : Samples (Samples (Cube (Fin (n+1))) m) b) : BinaryWork (Vector (BinaryFraction w) (2*r)) :=
  let packed := PackedPrefixArchive.pack archive
  let results := Vector.ofFn fun i => binaryMedianOfSampledWork w (fun x =>
    binaryProductWork (g x) (packedTerminalFeatureWithAccess order packed i x)) m b tape
  ⟨Vector.ofFn (fun i => (results.get i).value),2*packed.payloadBits+∑ i, (results.get i).gates⟩

def packedTerminalFitExtraSteps (n K w m b : ℕ) : ℕ :=
  2*(n*matrixTapePayload (2*K) K w)+(2*K)*(b*(m*packedTerminalFeatureExtraSteps n K w))

theorem packedTerminalCoefficientsWithAccess_extra {n r K P w m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    {archive : BinaryPrefixArchive w n r} {chain : PrefixChain n r}
    (ha : archive.Encodes chain) (hb : PrefixMapBounds K P chain) (hK : 0 < K)
    (tape : Samples (Samples (Cube (Fin (n+1))) m) b) :
    BinaryWork.Extra (packedTerminalCoefficientsWithAccess order g archive tape)
      (binaryTerminalCoefficientsOn order g archive m b tape) (packedTerminalFitExtraSteps n K w m b) := by
  let v i := binaryMedianOfSampledWork w (fun x => binaryProductWork (g x)
    (binaryTerminalFeatureOn order archive i x)) m b tape
  let u i := binaryMedianOfSampledWork w (fun x => binaryProductWork (g x)
    (packedTerminalFeatureWithAccess order (PackedPrefixArchive.pack archive) i x)) m b tape
  let S := b*(m*packedTerminalFeatureExtraSteps n K w)
  have h (i : Fin (2*r)) : BinaryWork.Extra (u i) (v i) S :=
    binaryMedianOfSampledWork_extra w m b _ _ _ tape (fun x =>
      packedTerminalProduct_extra (packedTerminalFeatureWithAccess_extra order ha hb hK i x))
  have hSum : (∑ i, (u i).gates) ≤ (∑ i, (v i).gates)+(2*r)*S := by
    exact (Finset.sum_le_sum (fun i _ => (h i).cost)).trans_eq (by simp [Finset.sum_add_distrib])
  constructor
  · simp only [packedTerminalCoefficientsWithAccess,binaryTerminalCoefficientsOn,packedTraining_vectorGet]
    exact congrArg Vector.ofFn (funext fun i => (h i).value)
  · simp only [packedTerminalCoefficientsWithAccess,binaryTerminalCoefficientsOn,packedTraining_vectorGet]
    change 2*(PackedPrefixArchive.pack archive).payloadBits+(∑ i, (u i).gates) ≤
      (∑ i, (v i).gates)+packedTerminalFitExtraSteps n K w m b
    have hP := Nat.mul_le_mul_left 2 (PackedPrefixArchive.pack_payloadBits_le ha hb hK)
    have hR := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 (hb.rank_le hK))
    unfold packedTerminalFitExtraSteps
    change _ ≤ (∑ i, (v i).gates)+(2*(n*matrixTapePayload (2*K) K w)+(2*K)*S)
    omega

/-- Train the packed weak predictor while charging the actual sequential
reads used by the packed prefix and terminal-feature computations. -/
def binaryTrainPackedWeakWithAccess {n K w c d m b : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    BinaryWork (Option (PackedTerminalModel n (retainedDimension K n) w)) :=
  let train := binarySampledPrefixWithPackedAccess (K := K) order g n (Nat.le_succ n) seed.1
  match train.value with
  | none => ⟨none,train.gates⟩
  | some a =>
    let co := packedTerminalCoefficientsWithAccess order g a seed.2
    let out := PackedTerminalModel.pack a co.value
    ⟨some out,train.gates+co.gates+2*out.payloadBits⟩

theorem binaryTrainPackedWeakWithAccess_extra {n K w c d m b G : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n+1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hc : 0 < c) (hgate : ∀ x, (g x).gates ≤ G)
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hCap : D ≤ (2 : ℤ)^u) (hClear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : binaryPrefixSweepWidth (n+1) K u c ≤ w) :
    BinaryWork.Extra (binaryTrainPackedWeakWithAccess (K := K) order g seed)
      (binaryTrainPackedWeakModel (K := K) order g seed)
      (packedPrefixExtraBudget K w c d n+packedTerminalFitExtraSteps n K w m b+2*packedTerminalPayloadBound n K w) := by
  obtain ⟨archive,hSome,hEnc,_⟩ := binarySampledPrefix_polynomial order g g₀ hG hg hK hc
    hgate hD hCap hClear hw n (Nat.le_succ n) seed.1
  have hPrefix := binarySampledPrefixWithPackedAccess_extra order g g₀ hG hg hK hc hgate hD hCap hClear
    hw n (Nat.le_succ n) seed.1
  have hA := hPrefix.value.trans hSome
  have hBounds := sampleRationalPrefix_mapBounds hK order g₀ n (Nat.le_succ n) seed.1
  have hCoeff := packedTerminalCoefficientsWithAccess_extra order g hEnc hBounds hK seed.2
  have hSize := PackedTerminalModel.pack_payloadBits_le hEnc hBounds hK
    (packedTerminalCoefficientsWithAccess order g archive seed.2).value
  constructor
  · simp only [binaryTrainPackedWeakWithAccess,binaryTrainPackedWeakModel,hA,hSome,hCoeff.value]
  · simp only [binaryTrainPackedWeakWithAccess,binaryTrainPackedWeakModel,hA,hSome]
    exact (Nat.add_le_add (add_cost_le hPrefix.cost hCoeff.cost) (Nat.mul_le_mul_left 2 hSize)).trans_eq (by ring)

def packedSpectralWeakAccessPolynomial (n K w c d m b G : ℕ) : ℕ :=
  binaryWeakModelGateBound n K w c d m b G + n*packedPrefixExtraLevelPolynomial n K w c d +
    packedTerminalFitExtraSteps n K w m b+2*packedTerminalPayloadBound n K w

/-- Exact rational prediction and a bound on the complete modeled weak
training cost, including the prefix and terminal scalar access traffic. -/
theorem binaryTrainPackedWeakWithAccess_spec {n K w c d m b G : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (g₀ : Cube (Fin (n+1)) → ℚ) (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hc : 0 < c) (hm : 0 < m) (hgate : ∀ x, (g x).gates ≤ G)
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b)
    {D : ℤ} (hD : 0 < D) {u : ℕ} (hCap : D ≤ (2 : ℤ)^u) (hClear : ∀ x, ClearsDenominator D (g₀ x))
    (hw : binaryWeakModelWidth n K u c m ≤ w) :
    let out := binaryTrainPackedWeakWithAccess (K := K) order g seed
    ∃ model, out.value = some model ∧ out.gates ≤ packedSpectralWeakAccessPolynomial n K w c d m b G ∧
      model.payloadBits ≤ packedTerminalPayloadBound n K w ∧
      ∀ x, (model.evaluate order x).arithmetic.value.Valid ∧
        (model.evaluate order x).arithmetic.value.interpret = rationalTerminalFinalize (K := K) order g₀ seed x ∧
        (model.evaluate order x).arithmetic.gates ≤ binaryTerminalScoreGateBound n K w ∧
        (model.evaluate order x).readBits ≤ packedTerminalReadsBound n K w ∧
        (model.evaluate order x).writtenBits ≤ packedTerminalWritesBound n K w ∧
        (model.evaluate order x).peakRegisterBits ≤ packedTerminalPeakBound n K w := by
  have hcW : binaryPrefixSweepWidth (n+1) K u c ≤ w := by unfold binaryWeakModelWidth at hw; omega
  have hExtra := binaryTrainPackedWeakWithAccess_extra order g g₀ hG hg hK hc hgate seed hD hCap hClear hcW
  obtain ⟨model,hV,_,hGates,hPayload,hEval⟩ := binaryTrainPackedWeakModel_spec order g g₀ hG hg hK hc hm
    hgate seed hD hCap hClear hw
  refine ⟨model,hExtra.value.trans hV,?_,hPayload,hEval⟩
  have hP := packedPrefixExtraBudget_polynomial (j := n) (n := n) (w := w) (m := c) (b := d) le_rfl hK
  have h := Nat.add_le_add hGates (Nat.add_le_add_right
    (Nat.add_le_add_right hP (packedTerminalFitExtraSteps n K w m b)) (2*packedTerminalPayloadBound n K w))
  exact (hExtra.cost.trans h).trans_eq (by unfold packedSpectralWeakAccessPolynomial; ring)

end LeanPapers.LowRankCuts
