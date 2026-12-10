import LeanPapers.LowRankCuts.FairDNFTrainingConfidence
import LeanPapers.LowRankCuts.FairBitBudget
import LeanPapers.LowRankCuts.BinaryDNFPolynomial

/-! Exact bit counts for the full fair DNF training source. -/

namespace LeanPapers.LowRankCuts

private theorem cardSamples (A : Type*) [Fintype A] (m : ℕ) :
    Fintype.card (Samples A m) = Fintype.card A ^ m := by
  induction m with
  | zero => simp [Samples]
  | succ m ih =>
    change Fintype.card (A × Samples A m) = _
    rw [Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

private def fairPrefixBits (n m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => fairPrefixBits n m b j + ((n-(j+1)) + (j+1 + (j+1))) * m * b

private theorem fairPrefixTape_card (n m b j : ℕ) :
    Fintype.card (PrefixTape n m b j) = 2 ^ fairPrefixBits n m b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Fintype.card (PrefixTape n m b j × CutPool n (j+1) m b) = _
    simp only [CutPool, CutSample, Cube, Fintype.card_prod, cardSamples, Fintype.card_pi_const,
      Fintype.card_bool, ih, fairPrefixBits, ← pow_add, ← pow_mul]

private def fairSpectralBits (n R : ℕ) (ε : ℚ) : ℕ :=
  let K := rationalSweepWidth (n+1) R ε
  let d := rationalSweepTerminalDim n R ε
  fairPrefixBits (n+1) (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K) n +
    (n+1) * rationalBlockSamples (rationalTerminalTolerance d ε) * sweepConfidenceBlocks d

private theorem fairSpectralTape_card (n R : ℕ) (ε : ℚ) :
    Fintype.card (RationalSweepSeed n R ε) = 2 ^ fairSpectralBits n R ε := by
  simp only [RationalSweepSeed, fairSpectralBits, Fintype.card_prod, fairPrefixTape_card, cardSamples,
    Cube, Fintype.card_pi_const, Fintype.card_bool, ← pow_mul, ← pow_add]

private def fairNoisyCubeBits (n : ℕ) (α : ℚ) (cap : ℕ) : ℕ :=
  (1 + fairBernoulliInputBits (unsignedBits ((1 - α) / 2 : ℚ).den) cap) * n

private theorem fairNoisyCubeTape_card (n : ℕ) (α : ℚ) (cap : ℕ) :
    Fintype.card (FairNoiseCubeTape (Fin n) α cap) = 2 ^ fairNoisyCubeBits n α cap := by
  simp only [FairNoiseCubeTape, FairNoisePairTape, fairNoisyCubeBits, Fintype.card_pi_const,
    Fintype.card_prod, Fintype.card_bool, fairBernoulliTape_card, ← pow_succ', ← pow_mul, Nat.add_comm 1]

private def fairGraphBits (n s r k : ℕ) (γ : ℚ) (cap : ℕ) : ℕ :=
  let α := rationalCommonDNFNoise s r k γ
  let M := rationalCommonDNFGraphSamples n s r k γ
  fairNoisyCubeBits n α cap * M + fairNoisyCubeBits n (α^2) cap * M

private theorem fairGraphTape_card (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :
    Fintype.card (FairRationalGraphTape n s r k γ cap) = 2 ^ fairGraphBits n s r k γ cap := by
  simp only [FairRationalGraphTape, fairGraphBits, Fintype.card_prod, cardSamples, fairNoisyCubeTape_card,
    ← pow_mul, ← pow_add]

private def fairTrialBits (n s r k : ℕ) (γ : ℚ) (cap : ℕ) : ℕ :=
  let q := rationalDNFCenterRate s r k γ
  let R := rationalCommonDNFRank (n+1) s r k γ
  let ε := 8 * (commonDNFHit k γ / rationalCommonDNFNorm s r k γ)
  (fairBernoulliInputBits (unsignedBits q.den) cap * (n+1) + fairSpectralBits n R ε) *
    rationalDNFTrialCount s r k γ

private theorem fairTrialTape_card (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :
    Fintype.card (DNFFairTrialTape n s r k γ cap) = 2 ^ fairTrialBits n s r k γ cap := by
  change Fintype.card (Samples (FairCenterTape (Fin (n+1)) (rationalDNFCenterRate s r k γ) cap ×
    DNFFairSpectralTape n s r k γ) (rationalDNFTrialCount s r k γ)) = _
  rw [cardSamples, Fintype.card_prod, fairSpectralTape_card, Fintype.card_pi_const, fairBernoulliTape_card]
  simp only [fairTrialBits, ← pow_mul, ← pow_add]

private def fairWeakBits (n s r k : ℕ) (γ : ℚ) (cap : ℕ) : ℕ :=
  fairGraphBits (n+1) s r k γ cap + (fairTrialBits n s r k γ cap +
    (n+1) * rationalBlockSamples (rationalCommonDNFTrialScore s r k γ / 2) *
      validationBlockCount (rationalDNFTrialCount s r k γ))

private theorem fairWeakTape_card (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :
    Fintype.card (DNFFairWeakTape n s r k γ cap) = 2 ^ fairWeakBits n s r k γ cap := by
  change Fintype.card (FairRationalGraphTape (n+1) s r k γ cap ×
    (DNFFairTrialTape n s r k γ cap × RationalDNFValidationTape n s r k γ)) = _
  rw [Fintype.card_prod, fairGraphTape_card, Fintype.card_prod, fairTrialTape_card]
  simp only [RationalDNFValidationTape, fairWeakBits, cardSamples, Cube, Fintype.card_pi_const,
    Fintype.card_bool, ← pow_mul, ← pow_add]

private def fairRoundBits (n s r k : ℕ) (γ : ℚ) (cap : ℕ) (cfg : RationalBoostParameters) : ℕ :=
  fairWeakBits n s r k γ cap * cfg.weakCalls + (n+1) * cfg.blockSize * cfg.blocks

private theorem fairRoundTape_card (n s r k : ℕ) (γ : ℚ) (cap : ℕ) (cfg : RationalBoostParameters) :
    Fintype.card (DNFFairRoundTape n s r k γ cap cfg) = 2 ^ fairRoundBits n s r k γ cap cfg := by
  change Fintype.card (Samples (DNFFairWeakTape n s r k γ cap) cfg.weakCalls ×
    Samples (Samples (Cube (Fin (n+1))) cfg.blockSize) cfg.blocks) = _
  rw [Fintype.card_prod, cardSamples, fairWeakTape_card]
  simp only [fairRoundBits, cardSamples, Cube, Fintype.card_pi_const, Fintype.card_bool, ← pow_mul, ← pow_add]

/-- The number of fair Boolean inputs in the actual allocated training source. -/
def dnfFairTrainingBits (n s r k : ℕ) (ε : ℚ) (cap : ℕ) : ℕ :=
  let η := rationalDNFAgnosticStep s r k ε
  fairRoundBits n s r k (ε/8) cap (rationalLogarithmicBoostParameters η) * rationalBoostCap η

theorem dnfFairTrainingTape_card (n s r k : ℕ) (ε : ℚ) (cap : ℕ) :
    Fintype.card (DNFFairTrainingTape n s r k ε cap) = 2 ^ dnfFairTrainingBits n s r k ε cap := by
  simp only [DNFFairTrainingTape, dnfFairTrainingBits, cardSamples, fairRoundTape_card, ← pow_mul]

private theorem fairPrefixBits_le (n m b j : ℕ) :
    fairPrefixBits n m b j ≤ j * (n + 2*j) * m * b := by
  induction j with
  | zero => simp [fairPrefixBits]
  | succ j ih =>
    have h₁ : fairPrefixBits n m b j ≤ j * (n + 2*(j+1)) * m * b := ih.trans (by gcongr; omega)
    have h₂ : ((n-(j+1)) + (j+1 + (j+1))) * m * b ≤ (n + 2*(j+1)) * m * b := by
      apply Nat.mul_le_mul_right b
      apply Nat.mul_le_mul_right m
      have h := Nat.sub_le n (j+1)
      omega
    rw [fairPrefixBits]
    exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

private def fairSpectralBitsAt (r : ℕ) (x : DNFResourceInput) : ℕ :=
  let n := dnfRawDimension x
  let K := dnfBinarySweepWidth r x
  let d := dnfBinaryTerminalDim r x
  let ε := dnfSweepAccuracy r x
  fairPrefixBits (n+1) (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K) n +
    (n+1) * rationalBlockSamples (rationalTerminalTolerance d ε) * sweepConfidenceBlocks d

private theorem fairSpectralBitsAt_growth (r : ℕ) : DNFNatGrowth (fairSpectralBitsAt r) := by
  let n := dnfRawDimension
  let C (x : DNFResourceInput) := rationalBlockSamples (rationalCovTolerance (dnfBinarySweepWidth r x))
  let B (x : DNFResourceInput) := realPrefixBlocks (n x) (dnfBinarySweepWidth r x)
  have hn := dnfRawDimension_growth
  have hd := hn.add (DNFNatGrowth.constant 1)
  have hC : DNFNatGrowth C := dnfCovarianceSamples_growth r
  have hB : DNFNatGrowth B := dnfBinaryPrefixBlocks_growth r
  have hp : DNFNatGrowth (fun x => fairPrefixBits (n x+1) (C x) (B x) (n x)) :=
    ((((hn.mul (hd.add ((DNFNatGrowth.constant 2).mul hn))).mul hC).mul hB)).ofLe (fun x => fairPrefixBits_le _ _ _ _)
  exact hp.add ((hd.mul (dnfBinaryTerminalSamples_growth r)).mul ((dnfBinaryTerminalDim_growth r).sweepBlocks))

private theorem naturalWordFits (n : ℕ) : RationalWordFits (unsignedBits n) (n : ℚ) := by
  have h : (1 : ℕ) < 2 ^ unsignedBits n :=
    one_lt_pow₀ (by decide) (by unfold unsignedBits; omega)
  simpa only [RationalWordFits, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast] using
    And.intro (unsignedBits_spec n) h

private theorem centerWidth_growth (r : ℕ) :
    DNFNatGrowth (fun x => unsignedBits (rationalDNFCenterRate x.s r x.k x.edge).den) := by
  let N (x : DNFResourceInput) := 8 * (rationalDNFBagDegree x.s r x.k x.edge + 1)
  have hN : DNFNatGrowth N := by
    apply DNFNatGrowth.ofRadius
    refine (dnfMarkRadius_radius r).of_le (fun _ => Nat.cast_nonneg _) (fun x => ?_)
    have h : rationalDNFMarkRadius x.s r x.k x.edge = 4 * (N x : ℚ) := by
      simp only [rationalDNFMarkRadius, rationalDNFCenterRate, N, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_one, div_div_eq_mul_div, div_one]
    rw [h]
    have hz : 0 ≤ (N x : ℚ) := Nat.cast_nonneg _
    linarith
  let p (x : DNFResourceInput) := 2 + unsignedBits (N x)
  have hp : DNFNatGrowth p := (DNFNatGrowth.constant 2).add hN.bits
  refine (hp.fraction.add (DNFNatGrowth.constant 1)).ofLe (fun x => ?_)
  have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  have he : rationalDNFCenterRate x.s r x.k x.edge = 1 / (N x : ℚ) := by
    simp only [rationalDNFCenterRate, N, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have h := RationalOp.eval_wordFits .div (h₁.mono (Nat.le_add_right _ _))
    ((naturalWordFits (N x)).mono (Nat.le_add_left _ 2))
  rw [RationalOp.eval, ← he] at h
  exact unsignedBits_le_of_le_pow h.2.le

private theorem flipWidth_le {α : ℚ} {p : ℕ} (h : RationalWordFits p α) :
    unsignedBits ((1 - α) / 2 : ℚ).den ≤ fractionWidth (fractionWidth (2+p)+2) + 1 := by
  have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  have h₂ : RationalWordFits 2 (2 : ℚ) := by unfold RationalWordFits; decide
  have hdiff := RationalOp.eval_wordFits .sub (h₁.mono (Nat.le_add_right _ _)) (h.mono (Nat.le_add_left _ 2))
  have hflip := RationalOp.eval_wordFits .div (hdiff.mono (Nat.le_add_right _ 2)) (h₂.mono (Nat.le_add_left _ _))
  exact unsignedBits_le_of_le_pow hflip.2.le

private theorem flipWidth_growth (r : ℕ) (d : ℕ) :
    DNFNatGrowth (fun x => unsignedBits ((1 - (rationalCommonDNFNoise x.s r x.k x.edge)^d) / 2 : ℚ).den) := by
  have hD : DNFNatGrowth (fun x => rationalDNFDegree x.s r x.k x.edge) := by
    apply DNFNatGrowth.ofRadius
    exact (dnfGraphDegree_radius r).of_le (fun _ => Nat.cast_nonneg _) (fun _ => le_add_of_nonneg_right zero_le_one)
  let const (n : ℕ) := DNFNatGrowth.constant n
  have hp : DNFNatGrowth (fun x => rationalDNFNoiseBits (rationalDNFDegree x.s r x.k x.edge)) :=
    ((const 2).add (((const 2).add (((const 8).mul (hD.add (const 1))).bits)).fraction)).fraction
  have hpow := (hp.mul (const d)).add (const 1)
  have hbound := ((((const 2).add hpow).fraction.add (const 2)).fraction).add (const 1)
  exact hbound.ofLe (fun x => flipWidth_le (rationalWordFits_pow (rationalDNFGraphNoise_wordFits
    (rationalDNFDegree x.s r x.k x.edge)) d))

private def fairTrainingBiasedDrawsAt (r : ℕ) (x : DNFResourceInput) : ℕ :=
  let M := rationalCommonDNFGraphSamples x.n x.s r x.k x.edge
  let a := rationalDNFTrialCount x.s r x.k x.edge
  (x.n*M + x.n*M + x.n*a) * (dnfBoostCfgAt r x).weakCalls * rationalBoostCap (dnfBoostStepAt r x)

private theorem fairTrainingBiasedDrawsAt_growth (r : ℕ) : DNFNatGrowth (fairTrainingBiasedDrawsAt r) := by
  have hn := DNFNatGrowth.dim
  have hg := hn.mul (DNFNatGrowth.ofTotal (dnfGraphSamples_total r))
  have ht := hn.mul (DNFNatGrowth.ofTotal (dnfTrialCount_within r))
  have hc := DNFNatGrowth.ofTotal (dnfBoostCalls_within r)
  have hr := DNFNatGrowth.ofTotal (dnfBoostRounds_within r)
  exact ((((hg.add hg).add ht).mul hc).mul hr)

private def fairTrainingCapAt (r slack : ℕ) (x : DNFResourceInput) : ℕ :=
  unsignedBits (fairTrainingBiasedDrawsAt r x) + slack

private def fairTrainingBitsAt (r slack : ℕ) (x : DNFResourceInput) : ℕ :=
  let cap := fairTrainingCapAt r slack x
  let G := fairGraphBits x.n x.s r x.k x.edge cap
  let T := (fairBernoulliInputBits (unsignedBits (rationalDNFCenterRate x.s r x.k x.edge).den) cap * x.n +
      fairSpectralBitsAt r x) * rationalDNFTrialCount x.s r x.k x.edge
  let V := x.n * rationalBlockSamples (rationalCommonDNFTrialScore x.s r x.k x.edge / 2) *
    validationBlockCount (rationalDNFTrialCount x.s r x.k x.edge)
  let cfg := dnfBoostCfgAt r x
  ((G + (T + V)) * cfg.weakCalls + x.n * cfg.blockSize * cfg.blocks) * rationalBoostCap (dnfBoostStepAt r x)

private theorem fairTrainingBitsAt_growth (r slack : ℕ) : DNFNatGrowth (fairTrainingBitsAt r slack) := by
  have hd := DNFNatGrowth.dim
  have hc : DNFNatGrowth (fairTrainingCapAt r slack) :=
    (fairTrainingBiasedDrawsAt_growth r).bits.add (DNFNatGrowth.constant slack)
  have hG := DNFNatGrowth.ofTotal (dnfGraphSamples_total r)
  have h₁ : DNFNatGrowth (fun x => unsignedBits ((1 - rationalCommonDNFNoise x.s r x.k x.edge) / 2 : ℚ).den) := by
    simpa only [pow_one] using flipWidth_growth r 1
  have h₂ := flipWidth_growth r 2
  have hg₁ := (((DNFNatGrowth.constant 1).add (hc.mul h₁)).mul hd).mul hG
  have hg₂ := (((DNFNatGrowth.constant 1).add (hc.mul h₂)).mul hd).mul hG
  have ht := (((hc.mul (centerWidth_growth r)).mul hd).add (fairSpectralBitsAt_growth r)).mul
    (DNFNatGrowth.ofTotal (dnfTrialCount_within r))
  have hv := (hd.mul (DNFNatGrowth.ofTotal (dnfTrialSamples_within r))).mul
    (DNFNatGrowth.ofTotal (dnfTrialBlocks_within r))
  have hl := DNFNatGrowth.ofTotal (dnfBoostCalls_within r)
  have hb := (hd.mul (DNFNatGrowth.ofTotal (dnfBoostSamples_within r))).mul
    (DNFNatGrowth.ofTotal (dnfBoostBlocks_within r))
  have hR := DNFNatGrowth.ofTotal (dnfBoostRounds_within r)
  exact ((((hg₁.add hg₂).add (ht.add hv)).mul hl).add hb).mul hR

set_option maxHeartbeats 500000 in
/-- At fixed read bound and confidence slack, the allocated fair-bit count has
the same quasipolynomial dependence as the arithmetic gate budget. -/
theorem dnfFairTrainingBits_quasipolynomial (r slack : ℕ) : ∃ c : ℕ,
    ∀ (n s k : ℕ) (ε : ℚ) (hε : 0 < ε),
      dnfFairTrainingBits n s r k ε (dnfFairTrainingCap n s r k ε slack) ≤
        2 ^ (c * dnfBinaryScale ⟨n+1, s, k, ε/8, by positivity⟩) := by
  obtain ⟨c,hc⟩ := (fairTrainingBitsAt_growth r slack).cap
  refine ⟨c, fun n s k ε hε => ?_⟩
  let x : DNFResourceInput := ⟨n+1, s, k, ε/8, by positivity⟩
  have hn : dnfRawDimension x = n := by simp [dnfRawDimension, x]
  have h := hc x
  simpa only [fairTrainingBitsAt, fairTrainingCapAt, fairTrainingBiasedDrawsAt, fairSpectralBitsAt,
    dnfBinarySweepWidth, dnfBinaryTerminalDim, dnfSweepAccuracy, hn, x, dnfBoostCfgAt, dnfBoostStepAt,
    dnfFairWeakBiasedDraws, dnfFairTrainingBiasedDraws, dnfFairTrainingCap,
    fairSpectralBits, dnfFairTrainingBits, fairRoundBits, fairWeakBits, fairTrialBits, rationalDNFAgnosticStep] using h
end LeanPapers.LowRankCuts



