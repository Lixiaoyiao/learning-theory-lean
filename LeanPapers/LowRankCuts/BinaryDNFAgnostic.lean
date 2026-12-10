import LeanPapers.LowRankCuts.BinaryDNFBoost

/-! The statistical guarantee of binary DNF training on the actual finite tape law. -/

namespace LeanPapers.LowRankCuts

theorem rationalDNFAgnosticStep_abs_le_one (s r k : ℕ) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1 / 2) : |rationalDNFAgnosticStep s r k ε| ≤ 1 := by
  let γ := ε / 8
  let R := rationalDNFMarkRadius s r k γ
  let B := rationalCommonDNFNorm s r k γ
  let h := commonDNFHit k γ
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ ≤ 1 := by unfold γ; linarith
  have hR : 0 < R := by unfold R rationalDNFMarkRadius rationalDNFCenterRate; positivity
  have hmoment : 0 ≤ rationalDNFGraphMomentBound r γ := by unfold rationalDNFGraphMomentBound; positivity
  have hB : 1 ≤ B := by
    unfold B rationalCommonDNFNorm rationalDNFWitnessNorm
    have hh : 0 ≤ 4 * (((rationalDNFLongDegree r γ : ℚ) + 1) ^ 2 * R ^ rationalDNFLongDegree r γ) *
        rationalDNFGraphMomentBound r γ := by positivity
    exact le_add_of_nonneg_right (by positivity)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hhp : 0 ≤ h := by unfold h commonDNFHit; positivity
  have hh : h ≤ 1 := by
    unfold h commonDNFHit
    have hs : 0 < (8 : ℚ) * 2 ^ k := by positivity
    rw [div_le_iff₀ hs, one_mul]
    exact hγ'.trans ((show (1 : ℚ) ≤ 8 by norm_num).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by decide : (1 : ℚ) ≤ 2)) (by decide : (0 : ℚ) ≤ 8)))
  have hratio₀ : 0 ≤ h / B := div_nonneg hhp hBp.le
  have hratio₁ : h / B ≤ 1 := by rw [div_le_iff₀ hBp, one_mul]; exact hh.trans hB
  change |(h / B) ^ 2 / 64 / 8| ≤ _
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by decide : (0 : ℚ) < 8), one_mul,
    div_le_iff₀ (by decide : (0 : ℚ) < 64)]
  exact (pow_le_pow_left₀ hratio₀ hratio₁ 2).trans (by norm_num)

set_option maxHeartbeats 1200000 in
/-- The actual rational schedule and the binary realization give the same
prediction on each tape, hence the same agnostic guarantee. The certified
gate counts cover binary arithmetic, with sampling and memory access at the interface. -/
theorem binaryDNFAgnostic_probability_and_gates {n s r k : ℕ} (hr : 0 < r) {ε : ℚ}
    (hε : 0 < (ε : ℝ)) (hε' : (ε : ℝ) < 1 / 2) (f : Cube (Fin (n + 1)) → Bool) :
    let γ := ε / 8
    let δ := rationalCommonDNFTrialScore s r k γ
    let sweepε := 8 * (commonDNFHit k γ / rationalCommonDNFNorm s r k γ)
    let rank := rationalCommonDNFRank (n + 1) s r k γ
    let graphSamples := rationalCommonDNFGraphSamples (n + 1) s r k γ
    let a := rationalDNFTrialCount s r k γ
    let m := rationalBlockSamples (δ / 2)
    let b := validationBlockCount a
    let η := rationalDNFAgnosticStep s r k ε
    let cfg := rationalLogarithmicBoostParameters η
    let M := rationalBoostCap η
    let w := binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M
    let G := binaryDNFBoostEvaluationBound n rank sweepε w
    let B := binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε
    let labels := rationalBit ∘ f
    2 / 3 ≤ (rationalDNFTrainingLaw n s r k ε).expect (indicator (fun tape : RationalDNFTrainingTape n s r k ε =>
      let model := binaryDNFPredictFromTapes (n := n) (rank := rank) (a := a) (m := m) (b := b)
        (graphSamples := graphSamples) s r k γ sweepε δ cfg M f tape
      signedError (realCast labels) (realCast (fun x => (model.value x).value.interpret)) ≤
        sInf (signedError (realCast labels) '' boundedReadClass (n + 1) s r k) + (ε : ℝ) ∧
      model.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
      ∀ x, (model.value x).value.Valid ∧
        (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1)) := by
  let γ := ε / 8
  let δ := rationalCommonDNFTrialScore s r k γ
  let sweepε := 8 * (commonDNFHit k γ / rationalCommonDNFNorm s r k γ)
  let rank := rationalCommonDNFRank (n + 1) s r k γ
  let graphSamples := rationalCommonDNFGraphSamples (n + 1) s r k γ
  let a := rationalDNFTrialCount s r k γ
  let m := rationalBlockSamples (δ / 2)
  let b := validationBlockCount a
  let η := rationalDNFAgnosticStep s r k ε
  let cfg := rationalLogarithmicBoostParameters η
  let M := rationalBoostCap η
  let w := binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M
  let G := binaryDNFBoostEvaluationBound n rank sweepε w
  let B := binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε
  let labels := rationalBit ∘ f
  let BinaryTrain (tape : RationalDNFTrainingTape n s r k ε) :=
    binaryDNFPredictFromTapes (n := n) (rank := rank) (a := a) (m := m) (b := b)
      (graphSamples := graphSamples) s r k γ sweepε δ cfg M f tape
  let Opt := sInf (signedError (realCast labels) '' boundedReadClass (n + 1) s r k) + (ε : ℝ)
  let Target (tape : RationalDNFTrainingTape n s r k ε) :=
    signedError (realCast labels) (realCast (rationalDNFPredict n s r k ε labels tape)) ≤ Opt
  let Verified (tape : RationalDNFTrainingTape n s r k ε) :=
    signedError (realCast labels) (realCast (fun x => ((BinaryTrain tape).value x).value.interpret)) ≤ Opt ∧
      (BinaryTrain tape).gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
      ∀ x, ((BinaryTrain tape).value x).value.Valid ∧
        ((BinaryTrain tape).value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1
  have hεq : ε < (1 / 2 : ℚ) := (Rat.cast_lt (K := ℝ)).mp
    (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hε')
  have hsmall : |cfg.step| ≤ 1 := rationalDNFAgnosticStep_abs_le_one s r k
    (by exact_mod_cast hε) hεq
  have hblock : 0 < cfg.blockSize := by change 0 < ⌈64 / (η / 2) ^ 2⌉₊ + 1; omega
  have hm : 0 < m := rationalBlockSamples_pos _
  have hgr : 0 < graphSamples := by unfold graphSamples rationalCommonDNFGraphSamples; omega
  have hsigned : IsSigned (realCast labels) := by
    intro x
    cases h : f x <;> simp [labels, rationalBit, h]
  have hsame : Verified = Target := by
    funext tape
    apply propext
    obtain ⟨hgates, hpred⟩ := binaryDNFPredictFromTapes_spec (n := n) (rank := rank) (a := a) (m := m) (b := b)
      (graphSamples := graphSamples) s r k γ sweepε δ cfg M f hsmall hblock hm hgr tape
    have he : (fun x => ((BinaryTrain tape).value x).value.interpret) =
        rationalDNFPredict n s r k ε labels tape :=
      (funext fun x => (hpred x).2.1).trans (rationalDNFPredict_eq_execute n s r k ε labels tape).symm
    dsimp only [Verified, Target]
    rw [he]
    exact and_iff_left ⟨hgates, fun x => ⟨(hpred x).1, (hpred x).2.2⟩⟩
  change 2 / 3 ≤ (rationalDNFTrainingLaw n s r k ε).expect (indicator Verified)
  rw [hsame]
  exact rationalDNF_agnostic_probability hr hε hε' labels hsigned

end LeanPapers.LowRankCuts

