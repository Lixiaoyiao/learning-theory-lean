import LeanPapers.LowRankCuts.BinaryDNFAgnostic
import LeanPapers.LowRankCuts.BinaryDNFGateGrowth

/-! The statistical and arithmetic complexity guarantees at the paper's external parameters. -/

namespace LeanPapers.LowRankCuts
open LeanPapers.DirectSums.Risk (Law)

/-- At fixed read bound, the factors in this budget give quasipolynomial
accuracy dependence and polynomial dependence on dimension, term count,
and input rational bit length. The dependence on truncation k is exponential. -/
def dnfBinaryExternalGateBudget (c n s k : ℕ) (ε : ℚ) : ℕ :=
  2 ^ (c * (2 * (rationalDNFLogPrecision ε + 4) ^ 2 +
    4 * (k + dnfWidthInputLog s + 1) + rationalDyadicLogCap ((n : ℚ) + 1))) *
    (64 * (rationalWordBits ε + 1)) ^ c

private theorem two_pow_unsignedBits_le (q : ℕ) :
    2 ^ unsignedBits q ≤ 2 * (q + 1) := by
  rw [unsignedBits, pow_succ, Nat.mul_comm 2 (q + 1)]
  apply Nat.mul_le_mul_right 2
  exact (Nat.pow_le_pow_right (by decide) (Nat.log_mono_right (Nat.le_succ q))).trans
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero q))

private theorem eighth_precision_le {ε : ℚ} (hε : 0 < ε) :
    rationalDNFLogPrecision (ε / 8) ≤ rationalDNFLogPrecision ε + 4 := by
  have h := (DyadicBound.logCap (q := 1 / ε) (by positivity)).mul (DyadicBound.basePow 3)
  have he : (1 : ℚ) / (ε / 8) = (1 / ε) * 2 ^ 3 := by
    rw [one_div, inv_div, one_div, div_eq_mul_inv]
    ring
  simpa only [rationalDNFLogPrecision, he, Nat.add_assoc, Nat.reduceAdd] using h.logCap_le

private theorem eighth_bits_factor_le (ε : ℚ) :
    2 ^ unsignedBits (rationalWordBits (ε / 8)) ≤ 64 * (rationalWordBits ε + 1) := by
  have h := rationalQuotientWordBits_le ε 8
  have h8 : rationalWordBits (8 : ℚ) = 5 := by decide
  rw [h8, fractionWidth] at h
  exact (two_pow_unsignedBits_le _).trans (by omega)

private theorem dnfBinaryScale_external (c : ℕ) (x : DNFResourceInput) {ε : ℚ}
    (he : x.edge = ε / 8) (hε : 0 < ε) :
    2 ^ (c * dnfBinaryScale x) ≤ dnfBinaryExternalGateBudget c x.n x.s x.k ε := by
  have hs := dnfResourceScale_le x.n x.s x.k x.edge
  change x.totalScale ≤ _ at hs
  have hL := eighth_precision_le hε
  rw [← he] at hL
  have ht : x.totalScale ≤ 2 * (rationalDNFLogPrecision ε + 4) ^ 2 +
      4 * (x.k + dnfWidthInputLog x.s + 1) + rationalDyadicLogCap ((x.n : ℚ) + 1) :=
    hs.trans (by gcongr)
  unfold dnfBinaryScale dnfBinaryExternalGateBudget
  rw [Nat.mul_add, pow_add]
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c ht))
  rw [Nat.mul_comm c, pow_mul, he]
  exact Nat.pow_le_pow_left (eighth_bits_factor_le ε) _

set_option maxHeartbeats 800000 in
/-- A single constant at fixed read bound controls both the exact trainer's
arithmetic gate count and prediction under its actual finite tape law. -/
theorem binaryDNFAgnostic_probability_and_quasipolynomial_gates (r : ℕ) (hr : 0 < r) :
    ∃ c : ℕ, ∀ (n s k : ℕ) (ε : ℚ), 0 < (ε : ℝ) → (ε : ℝ) < 1 / 2 →
      ∀ f : Cube (Fin (n + 1)) → Bool,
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
      let labels := rationalBit ∘ f
      let budget := dnfBinaryExternalGateBudget c (n + 1) s k ε
      let model (tape : RationalDNFTrainingTape n s r k ε) :=
        binaryDNFPredictFromTapes (n := n) (rank := rank) (a := a) (m := m) (b := b)
          (graphSamples := graphSamples) s r k γ sweepε δ cfg M f tape
      2 / 3 ≤ (rationalDNFTrainingLaw n s r k ε).expect (indicator (fun tape =>
        signedError (realCast labels) (realCast (fun x => ((model tape).value x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' boundedReadClass (n + 1) s r k) + (ε : ℝ))) ∧
      ∀ tape, (model tape).gates ≤ budget ∧
        ∀ x, ((model tape).value x).value.Valid ∧ ((model tape).value x).gates ≤ budget := by
  obtain ⟨c, hc⟩ := ((dnfBinaryTrainGates_growth r).add (dnfBinaryPredictGates_growth r)).cap
  refine ⟨c, fun n s k ε hε hε' f => ?_⟩
  have hp : 0 < ε := by exact_mod_cast hε
  let x : DNFResourceInput := ⟨n + 1, s, k, ε / 8, by positivity⟩
  have h := (hc x).trans (dnfBinaryScale_external c x rfl hp)
  have htrain : dnfBinaryTrainGates r x ≤ dnfBinaryExternalGateBudget c (n + 1) s k ε :=
    (Nat.le_add_right _ _).trans h
  have hpredict : dnfBinaryPredictGates r x ≤ dnfBinaryExternalGateBudget c (n + 1) s k ε :=
    (Nat.le_add_left _ _).trans h
  have hraw : dnfRawDimension x = n := by simp [dnfRawDimension, x]
  simp only [dnfBinaryTrainGates, dnfBinaryPredictGates, dnfBinaryWeakTrainGates, dnfBinaryWeakEvalGates,
    dnfBinaryWidth, hraw] at htrain hpredict
  have hSrc := binaryDNFAgnostic_probability_and_gates (s := s) (k := k) hr hε hε' f
  constructor
  · refine hSrc.trans (Law.expect_mono _ ?_)
    intro tape
    unfold indicator
    split
    · rename_i ht
      rw [if_pos ht.1]
    · split <;> norm_num
  · intro tape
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
    have hεq : ε < (1 / 2 : ℚ) := (Rat.cast_lt (K := ℝ)).mp
      (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hε')
    have hsmall : |cfg.step| ≤ 1 := rationalDNFAgnosticStep_abs_le_one s r k hp hεq
    have hblock : 0 < cfg.blockSize := by change 0 < ⌈64 / (η / 2) ^ 2⌉₊ + 1; omega
    have hm : 0 < m := rationalBlockSamples_pos _
    have hgr : 0 < graphSamples := by unfold graphSamples rationalCommonDNFGraphSamples; omega
    obtain ⟨hg, hf⟩ := binaryDNFPredictFromTapes_spec (n := n) (rank := rank) (a := a) (m := m) (b := b)
      (graphSamples := graphSamples) s r k γ sweepε δ cfg M f hsmall hblock hm hgr tape
    exact ⟨hg.trans htrain, fun y => ⟨(hf y).1, (hf y).2.2.trans hpredict⟩⟩

end LeanPapers.LowRankCuts




