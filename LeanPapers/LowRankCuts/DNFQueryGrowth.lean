import LeanPapers.LowRankCuts.DNFWitnessResourceGrowth
import LeanPapers.LowRankCuts.RationalParameterBounds

/-! Quasipolynomial bounds on the actual graph, trial and boost query counts. -/

namespace LeanPapers.LowRankCuts

private abbrev Within (f : DNFResourceInput → ℚ) := DNFUniformBound DNFResourceInput.totalScale f
private abbrev literal (c : ℕ) := DNFUniformBound.natural total_ge_one c

private theorem ceil_within {f : DNFResourceInput → ℚ} (h : Within f) : Within (fun x => (⌈f x⌉₊:ℚ)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun x => ⟨by positivity,?_⟩⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (show (⌈f x⌉₊:ℚ) ≤ ((2^ (c*x.totalScale):ℕ):ℚ) from Nat.cast_le.mpr (hc x).ceil_le)

private theorem blockSamples_within {f : DNFResourceInput → ℚ} (h : Within (fun x => (f x)⁻¹)) :
    Within (fun x => (rationalBlockSamples (f x):ℚ)) := by
  have h' := (ceil_within ((literal 64).mul (h.pow 2))).add total_ge_one (literal 1)
  simpa only [rationalBlockSamples,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,inv_pow,div_eq_mul_inv] using h'

private theorem boostCap_within {f : DNFResourceInput → ℚ} (h : Within (fun x => (f x)⁻¹)) :
    Within (fun x => (rationalBoostCap (f x):ℚ)) := by
  have h' := (ceil_within ((literal 4).mul (h.pow 2))).add total_ge_one (literal 1)
  simpa only [rationalBoostCap,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,inv_pow,div_eq_mul_inv] using h'

theorem dnfTrialCount_within (r : ℕ) : Within (fun x => (rationalDNFTrialCount x.s r x.k x.edge:ℚ)) := by
  have h : Within (fun x => 7/(15*commonDNFHit x.k x.edge/(8*rationalCommonDNFNorm x.s r x.k x.edge))) := by
    have h₁ : Within (fun _ => (56/15:ℚ)) := (literal 56).of_le (fun _ => by norm_num) (fun _ => by norm_num)
    have h := (h₁.mul (dnfWitnessNorm_total r)).mul dnfInverseHit_total
    convert h using 1
    funext x
    rw [div_eq_mul_inv 7,inv_div,div_eq_mul_inv, mul_inv (15:ℚ)]
    ring
  simpa only [rationalDNFTrialCount,Nat.cast_add,Nat.cast_one] using
    (ceil_within h).add total_ge_one (literal 1)

theorem dnfTrialBlocks_within (r : ℕ) :
    Within (fun x => (validationBlockCount (rationalDNFTrialCount x.s r x.k x.edge):ℚ)) := by
  have h := (literal 2).mul ((dnfTrialCount_within r).add total_ge_one (literal 4))
  refine h.of_le (fun _ => by positivity) (fun x => ?_)
  have hb : (rationalDNFTrialCount x.s r x.k x.edge).log2 ≤ rationalDNFTrialCount x.s r x.k x.edge := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_self _ _
  have hn := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hb 4)
  unfold validationBlockCount
  exact_mod_cast hn

theorem dnfTrialSamples_within (r : ℕ) :
    Within (fun x => (rationalBlockSamples (rationalCommonDNFTrialScore x.s r x.k x.edge/2):ℚ)) := by
  refine blockSamples_within ?_
  convert (literal 2).mul (dnfTrialScoreInverse_total r) using 1
  funext x
  rw [inv_div,div_eq_mul_inv]
  norm_num

def dnfBoostStepAt (r : ℕ) (x : DNFResourceInput) : ℚ :=
  rationalCommonDNFTrialScore x.s r x.k x.edge/8

def dnfBoostCfgAt (r : ℕ) (x : DNFResourceInput) : RationalBoostParameters :=
  rationalLogarithmicBoostParameters (dnfBoostStepAt r x)

private theorem dnfBoostStepInv_within (r : ℕ) : Within (fun x => (dnfBoostStepAt r x)⁻¹) := by
  convert (literal 8).mul (dnfTrialScoreInverse_total r) using 1
  funext x
  rw [dnfBoostStepAt,inv_div,div_eq_mul_inv]
  norm_num

theorem dnfBoostRounds_within (r : ℕ) : Within (fun x => (rationalBoostCap (dnfBoostStepAt r x):ℚ)) :=
  boostCap_within (dnfBoostStepInv_within r)

theorem dnfBoostCalls_within (r : ℕ) : Within (fun x => ((dnfBoostCfgAt r x).weakCalls:ℚ)) := by
  have h := ((literal 6).mul (dnfBoostRounds_within r)).add total_ge_one (literal 1)
  refine h.of_le (fun _ => by positivity) (fun x => ?_)
  change ((Nat.log 2 (6*rationalBoostCap (dnfBoostStepAt r x))+1:ℕ):ℚ) ≤ _
  exact_mod_cast Nat.add_le_add_right (Nat.log_le_self _ _) 1

theorem dnfBoostSamples_within (r : ℕ) : Within (fun x => ((dnfBoostCfgAt r x).blockSize:ℚ)) := by
  change Within (fun x => (rationalBlockSamples (dnfBoostStepAt r x/2):ℚ))
  refine blockSamples_within ?_
  convert (literal 2).mul (dnfBoostStepInv_within r) using 1
  funext x
  rw [inv_div,div_eq_mul_inv]
  norm_num

theorem dnfBoostBlocks_within (r : ℕ) : Within (fun x => ((dnfBoostCfgAt r x).blocks:ℚ)) := by
  have hh := ((literal 6).mul (dnfBoostRounds_within r)).mul ((dnfBoostCalls_within r).add total_ge_one (literal 1))
  have h := (literal 2).mul (hh.add total_ge_one (literal 1))
  refine h.of_le (fun _ => by positivity) (fun x => ?_)
  let A := (dnfBoostCfgAt r x).weakCalls
  let M := rationalBoostCap (dnfBoostStepAt r x)
  change ((2*(Nat.log 2 (6*M*(A+1))+1):ℕ):ℚ) ≤ _
  exact_mod_cast Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.log_le_self _ _) 1)

def dnfSweepAccuracy (r : ℕ) (x : DNFResourceInput) : ℚ :=
  8*(commonDNFHit x.k x.edge/rationalCommonDNFNorm x.s r x.k x.edge)

theorem dnfSweepAccuracy_pos (r : ℕ) (x : DNFResourceInput) : 0 < dnfSweepAccuracy r x := by
  have hγ := x.edge_pos
  have hR : 0 < rationalDNFMarkRadius x.s r x.k x.edge := by
    unfold rationalDNFMarkRadius rationalDNFCenterRate
    positivity
  unfold dnfSweepAccuracy commonDNFHit rationalCommonDNFNorm rationalDNFWitnessNorm rationalDNFGraphMomentBound
  positivity

private theorem dnfWeakSpectralQueries_within (r : ℕ) : Within (fun x =>
    (realWeakQueryCount (x.n-1) (rationalCommonDNFRank x.n x.s r x.k x.edge) (dnfSweepAccuracy r x):ℕ)) := by
  let L (x : DNFResourceInput) := inverseAccuracy (dnfSweepAccuracy r x)
  let N (x : DNFResourceInput) : ℕ := x.n-1
  let R (x : DNFResourceInput) := rationalCommonDNFRank x.n x.s r x.k x.edge
  have hL : Within (fun x => (L x:ℚ)) := ceil_within (dnfSweepAccuracyInverse_total r)
  have hN : Within (fun x => (N x:ℚ)) := dnfInputSize_total.of_le (fun _ => by positivity) (fun x => by
    have h : (N x:ℚ) ≤ (x.n:ℚ) := Nat.cast_le.mpr (Nat.sub_le ..)
    linarith)
  have hN₁ := hN.add total_ge_one (literal 1)
  have hR : Within (fun x => (R x:ℚ)) := dnfRank_total r
  have hk := ((((literal 65536).mul (hN₁.pow 2)).mul hR).mul (hL.pow 2)).add total_ge_one (literal 1)
  have hd := (literal 2).mul hk
  have hb {f : DNFResourceInput → ℚ} (hf : Within f) :=
    (literal 2).mul (((literal 8).mul (hf.add total_ge_one (literal 1))).add total_ge_one (literal 1))
  have hC := ((literal 640000).mul (hk.pow 4)).add total_ge_one (literal 1)
  have hT := (((literal 1073741824).mul ((hd.add total_ge_one (literal 1)).pow 2)).mul (hL.pow 4)).add
    total_ge_one (literal 1)
  have h := ((((literal 2).mul hN).mul (hb (hN.mul (hd.pow 2)))).mul hC).add total_ge_one ((hb hd).mul hT)
  have hp : Within (fun x => (weakQueryPoly (N x) (R x) (L x):ℚ)) := by
    simpa only [weakQueryPoly,widthBound,covarianceSamplesBound,sweepBlocksBound,terminalSamplesBound,
      Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h
  exact hp.of_le (fun _ => by positivity) (fun x => by
    exact_mod_cast rationalWeakQueryCount_polynomial (N x) (R x) (dnfSweepAccuracy_pos r x)
      (L x) (inverseAccuracy_le _))

noncomputable def dnfWeakQueryCount (r : ℕ) (x : DNFResourceInput) : ℕ :=
  rationalCommonDNFGraphSamples x.n x.s r x.k x.edge*(4*x.n+8*x.n^2) +
    rationalDNFTrialCount x.s r x.k x.edge*realWeakQueryCount (x.n-1)
      (rationalCommonDNFRank x.n x.s r x.k x.edge) (dnfSweepAccuracy r x) +
    rationalBlockSamples (rationalCommonDNFTrialScore x.s r x.k x.edge/2)*
      validationBlockCount (rationalDNFTrialCount x.s r x.k x.edge)

noncomputable def dnfTrainingQueryCount (r : ℕ) (x : DNFResourceInput) : ℕ :=
  let cfg := dnfBoostCfgAt r x
  rationalBoostCap (dnfBoostStepAt r x)*(cfg.weakCalls*dnfWeakQueryCount r x+cfg.blockSize*cfg.blocks)

theorem dnfTrainingQueries_within (r : ℕ) : Within (fun x => (dnfTrainingQueryCount r x:ℚ)) := by
  have hn : Within (fun x => (x.n:ℚ)) := dnfInputSize_total.of_le (fun _ => by positivity) (fun _ => by linarith)
  have h₁ := (dnfGraphSamples_total r).mul (((literal 4).mul hn).add total_ge_one ((literal 8).mul (hn.pow 2)))
  have h₂ := (dnfTrialCount_within r).mul (dnfWeakSpectralQueries_within r)
  have h₃ := (dnfTrialSamples_within r).mul (dnfTrialBlocks_within r)
  have hweak := (h₁.add total_ge_one h₂).add total_ge_one h₃
  have h := (dnfBoostRounds_within r).mul (((dnfBoostCalls_within r).mul hweak).add total_ge_one
    ((dnfBoostSamples_within r).mul (dnfBoostBlocks_within r)))
  simpa only [dnfTrainingQueryCount,dnfWeakQueryCount,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

theorem dnfTrainingQueryCount_quasipolynomial (r : ℕ) : ∃ c : ℕ, ∀ x : DNFResourceInput,
    dnfTrainingQueryCount r x ≤ 2^(c*(2*(rationalDNFLogPrecision x.edge)^2 +
      4*(x.k+dnfWidthInputLog x.s+1)+rationalDyadicLogCap ((x.n:ℚ)+1))) := by
  obtain ⟨c,hc⟩ := dnfTrainingQueries_within r
  refine ⟨c,fun x => ?_⟩
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    ((hc x).weaken (Nat.mul_le_mul_left c (dnfResourceScale_le x.n x.s x.k x.edge))).le

end LeanPapers.LowRankCuts

