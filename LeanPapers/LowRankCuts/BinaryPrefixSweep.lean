import LeanPapers.LowRankCuts.BinaryPrefixStep

/-! The shared-prefix sweep retains only binary matrices between rounds. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def binarySampledPrefix {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → BinaryWork (Option (BinaryPrefixArchive w j (retainedDimension K j)))
  | 0, _, _ => ⟨some .start, 0⟩
  | j + 1, hj, z =>
    let prev := binarySampledPrefix order g j (by omega) z.1
    match prev.value with
    | none => ⟨none, prev.gates⟩
    | some archive =>
      let next := binaryPrefixStepOn order hj g archive z.2 K
      ⟨next.value.map (archive.extend ·), prev.gates + next.gates⟩

def binaryPrefixSweepWidth (n K u m : ℕ) : ℕ :=
  let e := covarianceDenExponent K n u + unsignedBits m
  binaryCovarianceRegisterWidth n K u m + binaryJacobiSweepWidthPoly (2 * K) K e (2 * (n + 1))

def binaryPrefixSweepLevelGateBound (n K w m b U : ℕ) : ℕ :=
  let d := 2 * K
  d ^ 2 * binaryMedianSampledWorkGateBound w m b (binaryCovarianceDrawGateBound n K w U) +
    (jacobiRoundsBound d K * binaryJacobiUpdateGateBound d w (jacobiDepthBound d K) +
      d ^ 2 * (binaryComparisonGateBound w + 1))

theorem binaryPrefixStepWidth_le_sweep {n j K u m : ℕ} (hj : j ≤ n) (hK : 0 < K) :
    binaryPrefixStepWidth j K u m ≤ binaryPrefixSweepWidth n K u m := by
  have hd := retainedDimension_bound hK j
  unfold binaryPrefixStepWidth binaryPrefixSweepWidth
  dsimp only
  apply Nat.add_le_add
  · unfold binaryCovarianceRegisterWidth
    dsimp only
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · unfold prefixFeatureRegisterWidth
        gcongr
      · apply RationalExpression.width_input_mono
        unfold fractionWidth
        gcongr
    · unfold covarianceDenExponent
      gcongr
  · unfold binaryJacobiSweepWidthPoly jacobiDenominatorBits jacobiDepthBound jacobiRoundsBound covarianceDenExponent
    gcongr

theorem binaryPrefixStepGateBound_le_sweep {n j K : ℕ} (w m b U : ℕ) (hj : j ≤ n) (hK : 0 < K) :
    binaryPrefixStepGateBound j K w m b U ≤ binaryPrefixSweepLevelGateBound n K w m b U := by
  have hd := retainedDimension_bound hK j
  simp only [binaryPrefixStepGateBound, binaryPrefixSweepLevelGateBound, binaryMedianSampledWorkGateBound,
    binaryCovarianceDrawGateBound, jacobiRoundsBound, jacobiDepthBound, binaryJacobiUpdateGateBound,
    binaryJacobiRoundGateBound, binaryJacobiStopGateBound, binaryJacobiCoefficientsGateBound,
    binaryJacobiParameterGateBound]
  gcongr

/-- A single fixed register width works on every prefix of every tape.
The prefix returned by one round is the binary input to the next. -/
theorem binarySampledPrefix_polynomial {n K m b w U : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m) (hgates : ∀ x, (g x).gates ≤ U)
    {E : ℤ} (hE : 0 < E) {u : ℕ} (hcap : E ≤ (2 : ℤ) ^ u)
    (hclear : ∀ x, ClearsDenominator E (g₀ x)) (hw : binaryPrefixSweepWidth n K u m ≤ w)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    let run := binarySampledPrefix (K := K) order g j hj z
    ∃ archive, run.value = some archive ∧
      archive.Encodes (sampleRationalPrefix n K m b order g₀ j hj z) ∧
      run.gates ≤ j * binaryPrefixSweepLevelGateBound n K w m b U := by
  induction j with
  | zero => exact ⟨.start, rfl, .start, by simp [binarySampledPrefix]⟩
  | succ j ih =>
    have hj' : j ≤ n := by omega
    obtain ⟨archive, hv, ha, hgprev⟩ := ih hj' z.1
    have hstep : binaryPrefixStepWidth j K u m ≤ w := (binaryPrefixStepWidth_le_sweep hj' hK).trans hw
    obtain ⟨R, hr, he, hcost⟩ := binarySampledPrefixStepOn_polynomial order hj g g₀ hG hg hK hm z.1 z.2
      hgates hE hcap hclear hstep archive ha
    let prev := binarySampledPrefix (K := K) order g j hj' z.1
    let next := binaryPrefixStepOn order hj g archive z.2 K
    have hv' : prev.value = some archive := hv
    have hr' : next.value = some R := hr
    refine ⟨archive.extend R, ?_, ?_, ?_⟩
    · simp only [binarySampledPrefix, hv, hr]
      rfl
    · let p := sampleRationalPrefix n K m b order g₀ j hj' z.1
      let c := rationalStageCovariance order hj g₀ p z.2
      change (archive.extend R).Encodes (rationalRetainedBasis p c K)
      apply BinaryPrefixArchive.Encodes.extend ha
      have hkeep : (fun i l => (materializeMatrix (rationalRetainedColumns c K))
        ((rationalExtensionIndex (retainedDimension K j)).symm (rationalExtensionIndex (retainedDimension K j) i)) l) =
        rationalRetainedColumns c K := by
        funext i l
        simp only [materializeMatrix_eq, Equiv.symm_apply_apply]
      rw [hkeep]
      exact he
    · simp only [binarySampledPrefix, hv, hr]
      change prev.gates + next.gates ≤ (j + 1) * binaryPrefixSweepLevelGateBound n K w m b U
      exact (Nat.add_le_add hgprev (hcost.trans (binaryPrefixStepGateBound_le_sweep w m b U hj' hK))).trans_eq
        (Nat.succ_mul j (binaryPrefixSweepLevelGateBound n K w m b U)).symm

end LeanPapers.LowRankCuts
