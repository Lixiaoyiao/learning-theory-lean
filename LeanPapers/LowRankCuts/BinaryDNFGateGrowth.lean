import LeanPapers.LowRankCuts.BinaryDNFWidthGrowth

/-! Boolean gate counts for the actual binary graph, sweep, validation, and boost schedule. -/

namespace LeanPapers.LowRankCuts

local macro "bound_growth" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact DNFNatGrowth.constant _
    | with_reducible apply DNFNatGrowth.add
    | with_reducible apply DNFNatGrowth.mul
    | with_reducible apply DNFNatGrowth.pow
    | with_reducible apply DNFNatGrowth.fraction)

private theorem growth_operation {w : DNFResourceInput → ℕ} (hw : DNFNatGrowth w) :
    DNFNatGrowth (fun x => registerOperationGateBound (w x)) := by
  dsimp only [registerOperationGateBound, wideOperationGateBound, binaryStoreOverhead, binaryEuclidStepGates]
  bound_growth

private theorem growth_comparison {w : DNFResourceInput → ℕ} (hw : DNFNatGrowth w) :
    DNFNatGrowth (fun x => binaryComparisonGateBound (w x)) := by
  dsimp only [binaryComparisonGateBound]
  bound_growth

private theorem growth_instruction {w : DNFResourceInput → ℕ} (hw : DNFNatGrowth w) :
    DNFNatGrowth (fun x => registerInstructionGateBound (w x)) := by
  have ho := growth_operation hw
  dsimp only [registerInstructionGateBound]
  bound_growth

private theorem growth_median {w m b G : DNFResourceInput → ℕ}
    (hw : DNFNatGrowth w) (hm : DNFNatGrowth m) (hb : DNFNatGrowth b) (hG : DNFNatGrowth G) :
    DNFNatGrowth (fun x => binaryMedianSampledWorkGateBound (w x) (m x) (b x) (G x)) := by
  have hi := growth_instruction hw
  have hc := growth_comparison hw
  dsimp only [binaryMedianSampledWorkGateBound]
  bound_growth

private theorem growth_move {w G : DNFResourceInput → ℕ} (hw : DNFNatGrowth w) (hG : DNFNatGrowth G) :
    DNFNatGrowth (fun x => binaryScoreMoveGateBound (w x) (G x)) := by
  have ho := growth_operation hw
  have hc := growth_comparison hw
  dsimp only [binaryScoreMoveGateBound, binaryBoostUpdateGateBound]
  bound_growth

private theorem growth_jacobi {m w depth : DNFResourceInput → ℕ}
    (hm : DNFNatGrowth m) (hw : DNFNatGrowth w) (hd : DNFNatGrowth depth) :
    DNFNatGrowth (fun x => binaryJacobiUpdateGateBound (m x) (w x) (depth x)) := by
  have ho := growth_operation hw
  have hc := growth_comparison hw
  have hi := growth_instruction hw
  dsimp only [binaryJacobiUpdateGateBound, binaryJacobiRoundGateBound, binaryJacobiStopGateBound,
    binaryJacobiCoefficientsGateBound, binaryJacobiParameterGateBound, binaryBisectionGateBound]
  bound_growth

private theorem growth_weak {n K w c d m b G : DNFResourceInput → ℕ}
    (hn : DNFNatGrowth n) (hK : DNFNatGrowth K) (hw : DNFNatGrowth w)
    (hc : DNFNatGrowth c) (hd : DNFNatGrowth d) (hm : DNFNatGrowth m)
    (hb : DNFNatGrowth b) (hG : DNFNatGrowth G) :
    DNFNatGrowth (fun x => binaryWeakModelGateBound (n x) (K x) (w x) (c x) (d x) (m x) (b x) (G x)) := by
  have ho := growth_operation hw
  have hi := growth_instruction hw
  have hcmp := growth_comparison hw
  have hD := (DNFNatGrowth.constant 2).mul hK
  have hDepth : DNFNatGrowth (fun x => jacobiDepthBound (2 * K x) (K x)) := by
    dsimp only [jacobiDepthBound]
    bound_growth
  have hRounds : DNFNatGrowth (fun x => jacobiRoundsBound (2 * K x) (K x)) := by
    dsimp only [jacobiRoundsBound]
    bound_growth
  have hj := growth_jacobi hD hw hDepth
  have ht : DNFNatGrowth (fun x => binaryTerminalDrawGateBound (n x) (K x) (w x) (G x)) := by
    dsimp only [binaryTerminalDrawGateBound, prefixFeatureLevelGateBound]
    bound_growth
  have hcv : DNFNatGrowth (fun x => binaryCovarianceDrawGateBound (n x + 1) (K x) (w x) (G x)) := by
    dsimp only [binaryCovarianceDrawGateBound, prefixFeatureLevelGateBound]
    bound_growth
  have hmT := growth_median hw hm hb ht
  have hmC := growth_median hw hc hd hcv
  dsimp only [binaryWeakModelGateBound, binaryPrefixSweepLevelGateBound]
  bound_growth

private theorem growth_closedBags {n w m G : DNFResourceInput → ℕ}
    (hn : DNFNatGrowth n) (hw : DNFNatGrowth w) (hm : DNFNatGrowth m) (hG : DNFNatGrowth G) :
    DNFNatGrowth (fun x => binaryClosedBagsGateBound (n x) (w x) (m x) (G x)) := by
  have ho := growth_operation hw
  have hc := growth_comparison hw
  let const (n : ℕ) := DNFNatGrowth.constant n
  let deriv {g : DNFResourceInput → ℕ} (hg : DNFNatGrowth g) :=
    ((const 2).mul hg).add ((const 2).mul ho)
  have hm₁ := growth_median hw hm (const 1) (((const 2).mul (deriv hG)).add ho)
  have hm₂ := growth_median hw hm (const 1) (((const 2).mul (deriv (deriv hG))).add ho)
  have hEdge := (((const 4).mul ho).add ((const 3).mul hc)).add (const 2)
  exact (hn.mul hm₁).add ((hn.pow 2).mul (hm₂.add hEdge))

def dnfBinaryWeakEvalGates (r : ℕ) (x : DNFResourceInput) : ℕ :=
  binaryDNFBoostEvaluationBound (dnfRawDimension x) (rationalCommonDNFRank x.n x.s r x.k x.edge)
    (dnfSweepAccuracy r x) (dnfBinaryWidth r x)

private theorem growth_eval (r : ℕ) : DNFNatGrowth (dnfBinaryWeakEvalGates r) := by
  have hn := dnfRawDimension_growth
  have hK := dnfBinarySweepWidth_growth r
  have hw := dnfBinaryWidth_growth r
  have hi := growth_instruction hw
  have ho := growth_operation hw
  have hc := growth_comparison hw
  let const (n : ℕ) := DNFNatGrowth.constant n
  have h2K := (const 2).mul hK
  have hstep := (((const 8).mul hK).add (const 1)).mul hi
  have hfeat := h2K.add (hK.mul hstep)
  exact ((((hn.mul hfeat).add h2K).add hstep).add ho).add (((const 2).mul hc).add (const 1))

def dnfBinaryWeakTrainGates (r : ℕ) (x : DNFResourceInput) : ℕ :=
  binaryDNFBoostWeakTrainingBound (dnfRawDimension x) (rationalCommonDNFRank x.n x.s r x.k x.edge)
    (rationalDNFTrialCount x.s r x.k x.edge) (rationalBlockSamples (rationalCommonDNFTrialScore x.s r x.k x.edge / 2))
    (validationBlockCount (rationalDNFTrialCount x.s r x.k x.edge))
    (rationalCommonDNFGraphSamples x.n x.s r x.k x.edge)
    (rationalBoostCap (dnfBoostStepAt r x)) (dnfBinaryWidth r x) (dnfSweepAccuracy r x)

private theorem growth_weakTrain (r : ℕ) : DNFNatGrowth (dnfBinaryWeakTrainGates r) := by
  let M (x : DNFResourceInput) := rationalBoostCap (dnfBoostStepAt r x)
  let L (x : DNFResourceInput) := M x * binaryScoreMoveGateBound (dnfBinaryWidth r x) (dnfBinaryWeakEvalGates r x) +
    2 * registerOperationGateBound (dnfBinaryWidth r x)
  have hn := dnfRawDimension_growth
  have hK := dnfBinarySweepWidth_growth r
  have hC := dnfCovarianceSamples_growth r
  have hD := dnfBinaryPrefixBlocks_growth r
  have hT := dnfBinaryTerminalSamples_growth r
  have hS := (dnfBinaryTerminalDim_growth r).sweepBlocks
  have hm := DNFNatGrowth.ofTotal (dnfTrialSamples_within r)
  have hb := DNFNatGrowth.ofTotal (dnfTrialBlocks_within r)
  have ha := DNFNatGrowth.ofTotal (dnfTrialCount_within r)
  have hM : DNFNatGrowth M := DNFNatGrowth.ofTotal (dnfBoostRounds_within r)
  have hw := dnfBinaryWidth_growth r
  have hg := growth_eval r
  have ho := growth_operation hw
  have hc := growth_comparison hw
  have hMove := growth_move hw hg
  have hL : DNFNatGrowth L := (hM.mul hMove).add ((DNFNatGrowth.constant 2).mul ho)
  have hGraph := growth_closedBags (hn.add (DNFNatGrowth.constant 1)) hw
    (DNFNatGrowth.ofTotal (dnfGraphSamples_total r)) hL
  have hWeak := growth_weak hn hK hw hC hD hT hS hL
  have hMed := growth_median hw hm hb ((hL.add hg).add ho)
  change DNFNatGrowth (fun x =>
    binaryClosedBagsGateBound (dnfRawDimension x + 1) (dnfBinaryWidth r x)
      (rationalCommonDNFGraphSamples x.n x.s r x.k x.edge) (L x) +
    rationalDNFTrialCount x.s r x.k x.edge *
      binaryDNFProposalTrainGateBound (dnfRawDimension x) (rationalCommonDNFRank x.n x.s r x.k x.edge)
        (dnfSweepAccuracy r x) (dnfBinaryWidth r x) (L x) +
    rationalDNFTrialCount x.s r x.k x.edge *
      binaryWeakTrialTestGateBound (dnfBinaryWidth r x)
        (rationalBlockSamples (rationalCommonDNFTrialScore x.s r x.k x.edge / 2))
        (validationBlockCount (rationalDNFTrialCount x.s r x.k x.edge)) (L x) (dnfBinaryWeakEvalGates r x))
  exact (hGraph.add (ha.mul hWeak)).add (ha.mul ((hMed.add hc).add (DNFNatGrowth.constant 1)))

def dnfBinaryTrainGates (r : ℕ) (x : DNFResourceInput) : ℕ :=
  let M := rationalBoostCap (dnfBoostStepAt r x)
  M * binaryBoostSelectionGateBound (dnfBoostCfgAt r x) M (dnfBinaryWidth r x)
    (dnfBinaryWeakTrainGates r x) (dnfBinaryWeakEvalGates r x)

def dnfBinaryPredictGates (r : ℕ) (x : DNFResourceInput) : ℕ :=
  let w := dnfBinaryWidth r x
  rationalBoostCap (dnfBoostStepAt r x) * binaryScoreMoveGateBound w (dnfBinaryWeakEvalGates r x) +
    binaryComparisonGateBound w + 1

theorem dnfBinaryTrainGates_growth (r : ℕ) : DNFNatGrowth (dnfBinaryTrainGates r) := by
  have hM := DNFNatGrowth.ofTotal (dnfBoostRounds_within r)
  have hw := dnfBinaryWidth_growth r
  have hB := growth_weakTrain r
  have hg := growth_eval r
  have ha := DNFNatGrowth.ofTotal (dnfBoostCalls_within r)
  have hm := DNFNatGrowth.ofTotal (dnfBoostSamples_within r)
  have hb := DNFNatGrowth.ofTotal (dnfBoostBlocks_within r)
  have ho := growth_operation hw
  have hc := growth_comparison hw
  have hMove := growth_move hw hg
  have hVal : DNFNatGrowth (fun x => binaryValidationSampleBound (rationalBoostCap (dnfBoostStepAt r x))
      (dnfBinaryWidth r x) (dnfBinaryWeakEvalGates r x)) :=
    (hM.mul hMove).add ((((DNFNatGrowth.constant 2).mul ho).add
      (hg.add (hc.add (DNFNatGrowth.constant 2)))).add ho)
  have hMed := growth_median hw hm hb hVal
  exact hM.mul (((ha.mul hB).add ho).add
    ((ha.add (DNFNatGrowth.constant 1)).mul ((hMed.add hc).add (DNFNatGrowth.constant 1))))

theorem dnfBinaryPredictGates_growth (r : ℕ) : DNFNatGrowth (dnfBinaryPredictGates r) := by
  have hM := DNFNatGrowth.ofTotal (dnfBoostRounds_within r)
  have hw := dnfBinaryWidth_growth r
  have hc := growth_comparison hw
  have hMove := growth_move hw (growth_eval r)
  exact ((hM.mul hMove).add hc).add (DNFNatGrowth.constant 1)

end LeanPapers.LowRankCuts


