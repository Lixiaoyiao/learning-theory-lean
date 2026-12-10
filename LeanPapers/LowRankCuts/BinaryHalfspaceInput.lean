import LeanPapers.LowRankCuts.BinarySpectralTape
import LeanPapers.LowRankCuts.BinarySpectralLabelTable

/-! The binary learner's supplied randomness and scheduled labels have polynomial payload. -/

namespace LeanPapers.LowRankCuts

private theorem learnerQueryPoly_mono_rank {n R R' L : ℕ} (hR : R ≤ R') :
    learnerQueryPoly n R L ≤ learnerQueryPoly n R' L := by
  simp only [learnerQueryPoly, weakQueryPoly, widthBound, covarianceSamplesBound, terminalSamplesBound,
    sweepBlocksBound]
  gcongr

theorem binaryHalfspaceInputBits_le_poly {n : ℕ} {ε : ℚ} (hε : 0 < ε)
    (order : Equiv.Perm (Fin (n + 1)))
    (draws : RationalTrainingTape n (rationalHalfspaceRank (n + 1) ε) ε) :
    let R := rationalHalfspaceRank (n + 1) ε
    let L := inverseAccuracy ε
    rationalTrainingTapeBitCount n R ε +
        (rationalSpectralQueries n R ε order (rationalTrainingParameters ε) (rationalTrainingRounds ε) draws).length ≤
      (n + 2) * learnerQueryPoly n (widthBound (n + 1) 1 L) L := by
  let R := rationalHalfspaceRank (n + 1) ε
  let L := inverseAccuracy ε
  let R' := widthBound (n + 1) 1 L
  let Q := learnerQueryPoly n R' L
  have hr : R ≤ R' := rationalHalfspaceRank_bound _ (Nat.succ_pos _) hε
  have hq : learnerQueryPoly n R L ≤ Q := learnerQueryPoly_mono_rank hr
  have hbits := (rationalTrainingTapeBitCount_le_poly n R hε).trans (Nat.mul_le_mul_left (n + 1) hq)
  have hlabels := (binaryTrainingLabelBitCount_le_poly n R hε order draws).trans hq
  exact (Nat.add_le_add hbits hlabels).trans_eq (Nat.succ_mul (n + 1) Q).symm

/-- Uniform bits in the exact tape representation yield the same accuracy
and arithmetic-gate guarantee as uniform training tapes. -/
theorem binaryHalfspaceTraining_from_bits_probability_and_polynomial_gates
    {n : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1))) (f : Cube (Fin (n + 1)) → Bool)
    (code : RationalTrainingTape n (rationalHalfspaceRank (n + 1) ε) ε ≃
      Cube (Fin (rationalTrainingTapeBitCount n (rationalHalfspaceRank (n + 1) ε) ε))) :
    let R := rationalHalfspaceRank (n + 1) ε
    let cfg := rationalTrainingParameters ε
    let M := rationalTrainingRounds ε
    let L := inverseAccuracy ε
    let e := rationalInputDenBits ε
    let labels := rationalBit ∘ f
    2 / 3 ≤ eventMass (fun bits : Cube (Fin (rationalTrainingTapeBitCount n R ε)) =>
      let model := binarySpectralPredict n R ε order f cfg M (code.symm bits)
      signedError (realCast labels) (realCast (fun x => (model.value x).value.interpret)) ≤
        sInf (signedError (realCast labels) '' halfspaceClass (n + 1)) + (ε : ℝ) ∧
      model.gates ≤ polynomialHalfspaceTrainGates n L e ∧
      ∀ x, (model.value x).value.Valid ∧ (model.value x).gates ≤ polynomialHalfspaceEvalGates n L e) :=
  (binaryHalfspaceTraining_probability_and_polynomial_gates hε hε' order f).trans_eq
    (rationalTrainingTapeBitEquiv_eventMass n (rationalHalfspaceRank (n + 1) ε) ε code _).symm

end LeanPapers.LowRankCuts
