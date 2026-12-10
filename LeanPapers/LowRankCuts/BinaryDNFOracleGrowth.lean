import LeanPapers.LowRankCuts.BinaryDNFOracleTransfers
import LeanPapers.LowRankCuts.BinaryDNFPolynomial

/-! Quasipolynomial growth of the executed DNF Boolean arithmetic and label transfers. -/

namespace LeanPapers.LowRankCuts

private theorem spectralLabelReads_growth (r : ℕ) :
    DNFNatGrowth (fun x => binarySpectralLabelReads (dnfRawDimension x)
      (rationalCommonDNFRank x.n x.s r x.k x.edge) (dnfSweepAccuracy r x)) := by
  have hK := dnfBinarySweepWidth_growth r
  have hn := dnfRawDimension_growth
  have hc := dnfCovarianceSamples_growth r
  have hB := dnfBinaryPrefixBlocks_growth r
  have ht := dnfBinaryTerminalSamples_growth r
  have hT := (dnfBinaryTerminalDim_growth r).sweepBlocks
  have two := DNFNatGrowth.constant 2
  have hd := two.mul hK
  exact (hn.mul ((hd.pow 2).mul (hB.mul (hc.mul two)))).add (hd.mul (hT.mul ht))

private theorem dnfWeakLabelReads_growth (r : ℕ) :
    DNFNatGrowth (fun x => binaryDNFWeakLabelReads (dnfRawDimension x)
      (rationalCommonDNFRank x.n x.s r x.k x.edge) (rationalDNFTrialCount x.s r x.k x.edge)
      (rationalBlockSamples (rationalCommonDNFTrialScore x.s r x.k x.edge/2))
      (validationBlockCount (rationalDNFTrialCount x.s r x.k x.edge))
      (rationalCommonDNFGraphSamples x.n x.s r x.k x.edge) (dnfSweepAccuracy r x)) := by
  have hn := dnfRawDimension_growth.add (DNFNatGrowth.constant 1)
  have hg := DNFNatGrowth.ofTotal (dnfGraphSamples_total r)
  have hA := DNFNatGrowth.ofTotal (dnfTrialCount_within r)
  have hB := DNFNatGrowth.ofTotal (dnfTrialBlocks_within r)
  have hm := DNFNatGrowth.ofTotal (dnfTrialSamples_within r)
  have hgraph := (hn.mul (hg.mul (DNFNatGrowth.constant 4))).add
    ((hn.pow 2).mul (hg.mul (DNFNatGrowth.constant 8)))
  exact (hgraph.add (hA.mul (spectralLabelReads_growth r))).add (hA.mul (hB.mul hm))

def dnfBinaryOracleSteps (r : ℕ) (x : DNFResourceInput) : ℕ :=
  dnfBinaryTrainGates r x + binaryDNFOracleTransfersBound (dnfRawDimension x)
    (rationalCommonDNFRank x.n x.s r x.k x.edge) (rationalDNFTrialCount x.s r x.k x.edge)
    (rationalBlockSamples (rationalCommonDNFTrialScore x.s r x.k x.edge/2))
    (validationBlockCount (rationalDNFTrialCount x.s r x.k x.edge))
    (rationalCommonDNFGraphSamples x.n x.s r x.k x.edge) (rationalBoostCap (dnfBoostStepAt r x))
    (dnfSweepAccuracy r x) (dnfBoostCfgAt r x)

theorem dnfBinaryOracleSteps_growth (r : ℕ) : DNFNatGrowth (dnfBinaryOracleSteps r) := by
  have ho := DNFNatGrowth.ofTotal (dnfBoostRounds_within r)
  have hA := DNFNatGrowth.ofTotal (dnfBoostCalls_within r)
  have hB := DNFNatGrowth.ofTotal (dnfBoostBlocks_within r)
  have hm := DNFNatGrowth.ofTotal (dnfBoostSamples_within r)
  have hW := dnfWeakLabelReads_growth r
  have hk := dnfRawDimension_growth.add (DNFNatGrowth.constant 3)
  have h := (hA.mul hW).add ((hA.add (DNFNatGrowth.constant 1)).mul (hB.mul hm))
  exact (dnfBinaryTrainGates_growth r).add (ho.mul (h.mul hk))

macro "binaryDNFAgnosticWithOracleTransfers(" n:term "," s:term "," r:term "," k:term "," eps:term ","
    f:term "," tape:term ")" : term =>
  `(let γ := $eps / 8
     let δ := rationalCommonDNFTrialScore $s $r $k γ
     let sweepε := 8 * (commonDNFHit $k γ / rationalCommonDNFNorm $s $r $k γ)
     let rank := rationalCommonDNFRank ($n+1) $s $r $k γ
     let graphSamples := rationalCommonDNFGraphSamples ($n+1) $s $r $k γ
     let a := rationalDNFTrialCount $s $r $k γ
     let m := rationalBlockSamples (δ / 2)
     let b := validationBlockCount a
     let η := rationalDNFAgnosticStep $s $r $k $eps
     binaryDNFPredictWithOracleTransfers (n := $n) (rank := rank) (a := a) (m := m) (b := b)
       (graphSamples := graphSamples) $s $r $k γ sweepε δ (rationalLogarithmicBoostParameters η)
       (rationalBoostCap η) (cubeMembershipPort $f) $tape)

set_option maxHeartbeats 850000 in
theorem binaryDNFAgnosticWithOracleTransfers_spec (n s r k : ℕ) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (f : Cube (Fin (n+1)) → Bool)
    (tape : RationalDNFTrainingTape n s r k ε) :
    let resource : DNFResourceInput := ⟨n+1, s, k, ε/8, by positivity⟩
    let out := binaryDNFAgnosticWithOracleTransfers(n,s,r,k,ε,f,tape)
    out.gates ≤ dnfBinaryOracleSteps r resource ∧
      ∀ y, (out.value y).value.Valid ∧
        (out.value y).value.interpret = rationalDNFPredict n s r k ε (rationalBit ∘ f) tape y ∧
        (out.value y).gates ≤ dnfBinaryPredictGates r resource := by
  let γ := ε/8
  let δ := rationalCommonDNFTrialScore s r k γ
  let sweepε := 8 * (commonDNFHit k γ / rationalCommonDNFNorm s r k γ)
  let rank := rationalCommonDNFRank (n+1) s r k γ
  let graphSamples := rationalCommonDNFGraphSamples (n+1) s r k γ
  let a := rationalDNFTrialCount s r k γ
  let m := rationalBlockSamples (δ/2)
  let b := validationBlockCount a
  let η := rationalDNFAgnosticStep s r k ε
  let cfg := rationalLogarithmicBoostParameters η
  let M := rationalBoostCap η
  have hsmall : |cfg.step| ≤ 1 := rationalDNFAgnosticStep_abs_le_one s r k hε hε'
  have hblock : 0 < cfg.blockSize := by change 0 < ⌈64 / (η / 2)^2⌉₊+1; omega
  have hm : 0 < m := rationalBlockSamples_pos _
  have hg : 0 < graphSamples := by unfold graphSamples rationalCommonDNFGraphSamples; omega
  have hspec := binaryDNFPredictWithOracleTransfers_spec (n := n) (rank := rank) (a := a) (m := m) (b := b)
    (graphSamples := graphSamples) s r k γ sweepε δ cfg M f hsmall hblock hm hg tape
  let x : DNFResourceInput := ⟨n+1, s, k, γ, by unfold γ; positivity⟩
  have hn : dnfRawDimension x = n := by simp [dnfRawDimension, x]
  constructor
  · simpa only [dnfBinaryOracleSteps, dnfBinaryTrainGates, dnfBinaryWidth, dnfBinaryWeakTrainGates,
      dnfBinaryWeakEvalGates, hn] using hspec.1
  · intro y
    obtain ⟨hv, he, hb⟩ := hspec.2 y
    refine ⟨hv, he.trans (congrFun (rationalDNFPredict_eq_execute n s r k ε (rationalBit ∘ f) tape).symm y), ?_⟩
    simpa only [dnfBinaryPredictGates, dnfBinaryWeakEvalGates, dnfBinaryWidth, hn] using hb

theorem binaryDNFAgnosticWithOracleTransfers_quasipolynomial (r : ℕ) :
    ∃ c : ℕ, ∀ (n s k : ℕ) (ε : ℚ) (hε : 0 < ε) (_ : ε < 1/2) (f : Cube (Fin (n+1)) → Bool)
      (tape : RationalDNFTrainingTape n s r k ε),
      let x : DNFResourceInput := ⟨n+1, s, k, ε/8, by positivity⟩
      let out := binaryDNFAgnosticWithOracleTransfers(n,s,r,k,ε,f,tape)
      out.gates ≤ 2^(c*dnfBinaryScale x) ∧
        ∀ y, (out.value y).value.Valid ∧
          (out.value y).value.interpret = rationalDNFPredict n s r k ε (rationalBit ∘ f) tape y ∧
          (out.value y).gates ≤ 2^(c*dnfBinaryScale x) := by
  obtain ⟨c,h⟩ := ((dnfBinaryOracleSteps_growth r).add (dnfBinaryPredictGates_growth r)).cap
  refine ⟨c, fun n s k ε hε hε' f tape => ?_⟩
  let x : DNFResourceInput := ⟨n+1, s, k, ε/8, by positivity⟩
  obtain ⟨ht,hp⟩ := binaryDNFAgnosticWithOracleTransfers_spec n s r k hε hε' f tape
  exact ⟨ht.trans ((Nat.le_add_right _ _).trans (h x)), fun y =>
    ⟨(hp y).1, (hp y).2.1, (hp y).2.2.trans ((Nat.le_add_left _ _).trans (h x))⟩⟩

end LeanPapers.LowRankCuts

