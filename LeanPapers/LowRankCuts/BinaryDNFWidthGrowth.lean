import LeanPapers.LowRankCuts.BinaryDNFScheduleGrowth

/-! Bit widths of the registers used by the complete DNF trainer. -/

namespace LeanPapers.LowRankCuts

namespace DNFNatGrowth

theorem natLog {f : DNFResourceInput → ℕ} (hf : DNFNatGrowth f) (b : ℕ) :
    DNFNatGrowth (fun x => Nat.log b (f x)) :=
  hf.ofLe (fun x => Nat.log_le_self b (f x))

theorem ceil {f : DNFResourceInput → ℚ} (hf : DNFUniformBound dnfBinaryScale f) :
    DNFNatGrowth (fun x => ⌈f x⌉₊) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨c,fun x => ⟨Nat.cast_nonneg _,?_⟩⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr (hc x).ceil_le

theorem cap {f : DNFResourceInput → ℕ} (h : DNFNatGrowth f) :
    ∃ c : ℕ, ∀ x, f x ≤ 2 ^ (c * dnfBinaryScale x) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x => (Nat.cast_le (α := ℚ)).mp (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hc x).le)⟩

end DNFNatGrowth

local macro "bound_growth" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact DNFNatGrowth.constant _
    | with_reducible apply DNFNatGrowth.add
    | with_reducible apply DNFNatGrowth.mul
    | with_reducible apply DNFNatGrowth.pow
    | with_reducible apply DNFNatGrowth.bits
    | with_reducible apply DNFNatGrowth.fraction
    | with_reducible apply DNFNatGrowth.natLog)

def dnfRawDimension (x : DNFResourceInput) : ℕ := x.n - 1

def dnfBinarySweepWidth (r : ℕ) (x : DNFResourceInput) : ℕ :=
  rationalSweepWidth (dnfRawDimension x + 1) (rationalCommonDNFRank x.n x.s r x.k x.edge) (dnfSweepAccuracy r x)

def dnfBinaryTerminalDim (r : ℕ) (x : DNFResourceInput) : ℕ :=
  rationalSweepTerminalDim (dnfRawDimension x) (rationalCommonDNFRank x.n x.s r x.k x.edge) (dnfSweepAccuracy r x)

theorem dnfRawDimension_growth : DNFNatGrowth dnfRawDimension :=
  DNFNatGrowth.dim.ofLe (fun x => Nat.sub_le x.n 1)

theorem dnfSweepInverseAccuracy_growth (r : ℕ) :
    DNFNatGrowth (fun x => inverseAccuracy (dnfSweepAccuracy r x)) :=
  DNFNatGrowth.ceil ((dnfSweepAccuracyInverse_total r).transfer (fun _ => Nat.le_add_right _ _))

theorem dnfBinarySweepWidth_growth (r : ℕ) : DNFNatGrowth (dnfBinarySweepWidth r) := by
  have hn := dnfRawDimension_growth
  have hr := DNFNatGrowth.ofTotal (dnfRank_total r)
  have hL := dnfSweepInverseAccuracy_growth r
  apply DNFNatGrowth.ofLe (g := fun x => widthBound (dnfRawDimension x + 1)
    (rationalCommonDNFRank x.n x.s r x.k x.edge) (inverseAccuracy (dnfSweepAccuracy r x)))
  · dsimp only [widthBound]
    bound_growth
  · intro x
    exact rationalSweepWidth_polynomial _ _ (dnfSweepAccuracy_pos r x) _ (inverseAccuracy_le _)

theorem dnfBinaryTerminalDim_growth (r : ℕ) : DNFNatGrowth (dnfBinaryTerminalDim r) :=
  ((DNFNatGrowth.constant 2).mul (dnfBinarySweepWidth_growth r)).ofLe
    (fun x => rationalSweepTerminalDim_le (dnfRawDimension x) _ _)

theorem dnfCovarianceSamples_growth (r : ℕ) :
    DNFNatGrowth (fun x => rationalBlockSamples (rationalCovTolerance (dnfBinarySweepWidth r x))) := by
  have hw := dnfBinarySweepWidth_growth r
  apply DNFNatGrowth.ofLe (g := fun x => covarianceSamplesBound (dnfBinarySweepWidth r x))
  · exact ((DNFNatGrowth.constant 640000).mul (hw.pow 4)).add (DNFNatGrowth.constant 1)
  · intro x
    exact rationalCovarianceSamples_polynomial _

theorem dnfBinaryTerminalSamples_growth (r : ℕ) :
    DNFNatGrowth (fun x => rationalBlockSamples (rationalTerminalTolerance
      (dnfBinaryTerminalDim r x) (dnfSweepAccuracy r x))) := by
  have hd := dnfBinaryTerminalDim_growth r
  have hL := dnfSweepInverseAccuracy_growth r
  apply DNFNatGrowth.ofLe (g := fun x => terminalSamplesBound (dnfBinaryTerminalDim r x)
    (inverseAccuracy (dnfSweepAccuracy r x)))
  · dsimp only [terminalSamplesBound]
    bound_growth
  · intro x
    exact rationalTerminalSamples_polynomial _ (dnfSweepAccuracy_pos r x) _ (inverseAccuracy_le _)

theorem DNFNatGrowth.sweepBlocks {a : DNFResourceInput → ℕ} (ha : DNFNatGrowth a) :
    DNFNatGrowth (fun x => sweepConfidenceBlocks (a x)) := by
  apply DNFNatGrowth.ofLe (g := fun x => sweepBlocksBound (a x))
  · dsimp only [sweepBlocksBound]
    bound_growth
  · intro x
    exact sweepConfidenceBlocks_polynomial _

theorem dnfBinaryPrefixBlocks_growth (r : ℕ) :
    DNFNatGrowth (fun x => realPrefixBlocks (dnfRawDimension x) (dnfBinarySweepWidth r x)) := by
  have hn := dnfRawDimension_growth
  have hK := dnfBinarySweepWidth_growth r
  exact (hn.mul (((DNFNatGrowth.constant 2).mul hK).pow 2)).sweepBlocks

theorem DNFNatGrowth.jacobiBits {m K : DNFResourceInput → ℕ} (hm : DNFNatGrowth m) (hK : DNFNatGrowth K) :
    DNFNatGrowth (fun x => jacobiDenominatorBits (m x) (K x)) := by
  dsimp only [jacobiDenominatorBits, jacobiDepthBound, jacobiRoundsBound]
  bound_growth

private theorem dnfSpectralFactorBits_growth (r : ℕ) :
    DNFNatGrowth (fun x => spectralWeakFactorBits (dnfRawDimension x)
      (rationalCommonDNFRank x.n x.s r x.k x.edge) (dnfSweepAccuracy r x)) := by
  have hn := dnfRawDimension_growth
  have hK := dnfBinarySweepWidth_growth r
  have ht := dnfBinaryTerminalSamples_growth r
  have hj := ((DNFNatGrowth.constant 2).mul hK).jacobiBits hK
  change DNFNatGrowth (fun x => 2 + 2 * (dnfRawDimension x *
    jacobiDenominatorBits (2 * dnfBinarySweepWidth r x) (dnfBinarySweepWidth r x)) +
      unsignedBits (rationalBlockSamples (rationalTerminalTolerance (dnfBinaryTerminalDim r x) (dnfSweepAccuracy r x))))
  exact (((DNFNatGrowth.constant 2).add ((DNFNatGrowth.constant 2).mul (hn.mul hj))).add ht.bits)

private theorem binaryWeakModelWidth_growth {n K p C T : DNFResourceInput → ℕ}
    (hn : DNFNatGrowth n) (hK : DNFNatGrowth K) (hp : DNFNatGrowth p)
    (hC : DNFNatGrowth C) (hT : DNFNatGrowth T) :
    DNFNatGrowth (fun x => binaryWeakModelWidth (n x) (K x) (p x) (C x) (T x)) := by
  apply DNFNatGrowth.ofLe (g := fun x => polynomialWeakWidth (n x) (K x) (p x) (C x) (T x))
  · have hj := ((DNFNatGrowth.constant 2).mul hK).jacobiBits hK
    dsimp only [polynomialWeakWidth, polynomialPrefixSweepWidth, polynomialCovarianceWidth, polynomialTerminalWidth,
      polynomialPrefixFeatureWidth, binaryJacobiSweepWidthPoly, covarianceDenExponent, jacobiDepthBound]
    bound_growth
  · intro x
    exact binaryWeakModelWidth_le_poly _ _ _ _ _

private theorem binaryClosedBagsWidth_growth {m p q : DNFResourceInput → ℕ}
    (hm : DNFNatGrowth m) (hp : DNFNatGrowth p) (hq : DNFNatGrowth q) :
    DNFNatGrowth (fun x => binaryClosedBagsWidth (m x) (p x) (q x)) := by
  dsimp only [binaryClosedBagsWidth, binaryGraphEnergyWidth, binaryGraphEstimateBits]
  bound_growth

def dnfBinaryWidth (r : ℕ) (x : DNFResourceInput) : ℕ :=
  binaryDNFBoostWidth (dnfRawDimension x) (rationalCommonDNFRank x.n x.s r x.k x.edge)
    (rationalBlockSamples (rationalCommonDNFTrialScore x.s r x.k x.edge / 2))
    (rationalCommonDNFGraphSamples x.n x.s r x.k x.edge)
    x.s r x.k x.edge (dnfSweepAccuracy r x) (rationalCommonDNFTrialScore x.s r x.k x.edge)
    (dnfBoostCfgAt r x) (rationalBoostCap (dnfBoostStepAt r x))

theorem dnfBinaryWidth_growth (r : ℕ) : DNFNatGrowth (dnfBinaryWidth r) := by
  have hn := dnfRawDimension_growth
  have hK := dnfBinarySweepWidth_growth r
  have hT := dnfBinaryTerminalSamples_growth r
  have hC := dnfCovarianceSamples_growth r
  have hm := DNFNatGrowth.ofTotal (dnfTrialSamples_within r)
  have hS := DNFNatGrowth.ofTotal (dnfGraphSamples_total r)
  have hq : DNFNatGrowth (fun x => rationalCommonDNFGraphParamBits (dnfRawDimension x + 1)
      x.s r x.k x.edge (rationalWordBits x.edge)) := by
    have hγ := dnfInputWordBits_growth
    have hD : DNFNatGrowth (fun x => rationalDNFDegree x.s r x.k x.edge) := by
      apply DNFNatGrowth.ofRadius
      exact (dnfGraphDegree_radius r).of_le (fun _ => Nat.cast_nonneg _) (fun _ => le_add_of_nonneg_right zero_le_one)
    have hw := DNFNatGrowth.ofRadius (dnfWidth_radius r)
    let const (n : ℕ) := DNFNatGrowth.constant n
    have hMoment := ((((const 2).add ((hγ.mul (const 5)).add (const 1))).fraction).mul
      (const (dnfGraphMomentExponent r))).add (const 1)
    have hNoise := ((const 2).add (((const 2).add (((const 8).mul (hD.add (const 1))).bits)).fraction)).fraction
    have hRatio := (hγ.add ((const 7).add hMoment).fraction).fraction
    have hTarget := (((hRatio.mul (const 2)).add (const 1)).add
      ((hNoise.mul ((const 2).mul hD)).add (const 1))).fraction
    have hPrec := (hTarget.add (((const 8).mul (((hn.add (const 1)).pow 2).add (const 1))).bits)).fraction
    have hThresh := ((hTarget.add (((const 2).add hNoise).fraction)).fraction.add
      (((const 4).mul (((const r).mul hw).add (const 1))).bits)).fraction.add (const 2)
    exact hPrec.add hThresh
  have hv := dnfValidationThresholdBits_growth r
  have hstep : DNFNatGrowth (fun x => unsignedBits (dnfBoostCfgAt r x).step.den) := dnfBoostStepDenBits_growth r
  have hgrowth : DNFNatGrowth (fun x => dnfBoostGrowthBits (dnfRawDimension x)
      (rationalCommonDNFRank x.n x.s r x.k x.edge) (dnfSweepAccuracy r x) (dnfBoostCfgAt r x)) :=
    hstep.add (dnfSpectralFactorBits_growth r)
  have hp : DNFNatGrowth (fun x => dnfBoostScoreExponent (dnfRawDimension x)
      (rationalCommonDNFRank x.n x.s r x.k x.edge) (dnfSweepAccuracy r x) (dnfBoostCfgAt r x)
      (rationalBoostCap (dnfBoostStepAt r x))) :=
    (DNFNatGrowth.ofTotal (dnfBoostRounds_within r)).mul hgrowth
  have hBlocks := DNFNatGrowth.ofTotal (dnfBoostSamples_within r)
  have hspectral := dnfSpectralFactorBits_growth r
  have hWeak := binaryWeakModelWidth_growth hn hK (hp.add (DNFNatGrowth.constant 1)) hC hT
  have hBags := binaryClosedBagsWidth_growth hS (hp.add (DNFNatGrowth.constant 1)) hq
  let const (n : ℕ) := DNFNatGrowth.constant n
  have hval := (((const 2).mul hp).add hspectral).add (const 1)
  have hStage := (((hBags.add hWeak).add ((hval.add hm.bits).add (const 1))).add hv).add (const 1)
  have hWord := (((hp.add hgrowth).add (const 3)).fraction).fraction
  exact (hStage.add hWord).add ((hval.add hBlocks.bits).add (const 1))

end LeanPapers.LowRankCuts




