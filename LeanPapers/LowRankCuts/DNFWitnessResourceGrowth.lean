import LeanPapers.LowRankCuts.DNFResourceGrowth
import LeanPapers.LowRankCuts.RationalDNFAgnostic

/-! Size bounds for the actual witness rank, success threshold and trial schedule. -/

namespace LeanPapers.LowRankCuts

private theorem radiusPos (x : DNFResourceInput) : 1 ≤ x.radiusScale := x.radiusScale_pos

private theorem dnfHead_le_total (x : DNFResourceInput) : x.k ≤ x.totalScale := by
  have h := (Nat.le_add_right x.k (dnfWidthInputLog x.s)).trans (Nat.lt_succ_sqrt' _).le
  have hU : Nat.sqrt (x.k+dnfWidthInputLog x.s)+1 ≤ x.radiusScale := by
    unfold DNFResourceInput.radiusScale dnfRadiusScale
    omega
  exact (h.trans (Nat.pow_le_pow_left hU 2)).trans x.radiusSquare_le_totalScale

theorem dnfInverseHit_total : DNFUniformBound DNFResourceInput.totalScale
    (fun x => (commonDNFHit x.k x.edge)⁻¹) := by
  have hk : DNFUniformBound DNFResourceInput.totalScale (fun x => (2:ℚ)^x.k) :=
    ⟨1,fun x => by rw [one_mul]; exact (DyadicBound.basePow _).weaken (dnfHead_le_total x)⟩
  have hγ := dnfInverseEdge_radius.transfer DNFResourceInput.radiusScale_le_totalScale
  have h := ((DNFUniformBound.natural total_ge_one 8).mul hk).mul hγ
  convert h using 1
  funext x
  rw [commonDNFHit,inv_div,div_eq_mul_inv,one_div]
  norm_num

private theorem dnfLongDegree_le_radius (r : ℕ) (x : DNFResourceInput) :
    rationalDNFLongDegree r x.edge ≤ dnfLinearScheduleFactor r*x.radiusScale :=
  (rationalDNFLinearSchedule_le r x.edge).2.2.1.trans (Nat.mul_le_mul_left _ x.logPrecision_le_radiusScale)

private theorem dnfShortDegree_le_radius (r : ℕ) (x : DNFResourceInput) :
    rationalDNFShortDegree r x.edge ≤ dnfLinearScheduleFactor r*x.radiusScale :=
  (rationalDNFLinearSchedule_le r x.edge).2.1.trans (Nat.mul_le_mul_left _ x.logPrecision_le_radiusScale)

theorem dnfWitnessNorm_total (r : ℕ) : DNFUniformBound DNFResourceInput.totalScale
    (fun x => rationalCommonDNFNorm x.s r x.k x.edge) := by
  let const (a : ℕ) := DNFUniformBound.natural total_ge_one a
  have hl := (dnfLinearSchedule_radius r).2.2.1.transfer DNFResourceInput.radiusScale_le_totalScale
  have hp := (dnfMarkRadius_radius r).pow_of_linear (dnfLongDegree_le_radius r)
  have hB := (dnfGraphMomentBound_radius r).transfer DNFResourceInput.radiusScale_le_totalScale
  have h := (const 1).add total_ge_one (((const 4).mul (((hl.add total_ge_one (const 1)).pow 2).mul hp)).mul hB)
  simpa only [rationalCommonDNFNorm,rationalDNFWitnessNorm,Nat.cast_ofNat,Nat.cast_one,mul_assoc] using h

private theorem dnfPreparedSmallCounts_radius (r : ℕ) :
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFShortCap r x.edge:ℚ)) ∧
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFExceptionCap r x.edge:ℚ)) := by
  have hw : DNFUniformBound DNFResourceInput.radiusScale (fun x => (2:ℚ)^rationalDNFShortWidth r x.edge) :=
    ⟨dnfLinearScheduleFactor r,fun x => (DyadicBound.basePow _).weaken
      ((rationalDNFLinearSchedule_le r x.edge).2.2.2.trans (Nat.mul_le_mul_left _ x.logPrecision_le_radiusScale))⟩
  have hd := (dnfLinearSchedule_radius r).1
  have hs := hd.mul hw
  constructor
  · simpa only [rationalDNFShortCap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hs
  · simpa only [rationalDNFExceptionCap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      ((DNFUniformBound.natural radiusPos r).mul (dnfLinearSchedule_radius r).2.2.2).mul hs

private theorem dnfSweepErrorScale_total (r : ℕ) : DNFUniformBound DNFResourceInput.totalScale
    (fun x => rationalDNFSweepErrorScale r x.edge (rationalDNFMarkRadius x.s r x.k x.edge)) := by
  let const (a : ℕ) := DNFUniformBound.natural total_ge_one a
  have hl := (dnfLinearSchedule_radius r).2.2.1.transfer DNFResourceInput.radiusScale_le_totalScale
  have hp := (dnfMarkRadius_radius r).pow_of_linear (dnfLongDegree_le_radius r)
  have hE := (((dnfPreparedSmallCounts_radius r).2).add radiusPos (DNFUniformBound.natural radiusPos 1)).pow_of_linear
    (dnfLongDegree_le_radius r)
  have h := ((const 4).mul (((hl.add total_ge_one (const 1)).pow 2).mul hp)).mul ((const 3).mul hE)
  simpa only [rationalDNFSweepErrorScale,Nat.cast_ofNat,Nat.cast_one] using h

private theorem dnfComponentCap_linear (r : ℕ) : ∃ c : ℕ, ∀ x : DNFResourceInput,
    rationalDNFComponentCap x.n x.s r x.k x.edge ≤ c*x.totalScale := by
  let const (a : ℕ) := DNFUniformBound.natural total_ge_one a
  have hn : DNFUniformBound DNFResourceInput.totalScale (fun x => (x.n:ℚ)) :=
    dnfInputSize_total.of_le (fun _ => by positivity) (fun _ => by linarith)
  have h := ((hn.mul (const 2)).mul (dnfWitnessNorm_total r)).mul dnfInverseHit_total
  have h' : DNFUniformBound DNFResourceInput.totalScale (fun x =>
      (x.n:ℚ)*rationalDNFCenterRate x.s r x.k x.edge*2*rationalCommonDNFNorm x.s r x.k x.edge/
        commonDNFHit x.k x.edge) := by
    have hb (x : DNFResourceInput) : 0 ≤ rationalCommonDNFNorm x.s r x.k x.edge := by
      obtain ⟨c,hc⟩ := dnfWitnessNorm_total r
      exact (hc x).nonneg
    refine h.of_le (fun x => ?_) (fun x => ?_)
    · have hγ := x.edge_pos
      unfold rationalDNFCenterRate commonDNFHit
      exact div_nonneg (mul_nonneg (by positivity) (hb x)) (by positivity)
    · rw [div_eq_mul_inv]
      have hq := (rationalDNFCenterRate_budgets x.s r x.k x.edge).2.1
      have hq' : rationalDNFCenterRate x.s r x.k x.edge ≤ 1 := by exact_mod_cast hq
      have hg := x.edge_pos
      have hi : 0 ≤ (commonDNFHit x.k x.edge)⁻¹ := by unfold commonDNFHit; positivity
      have hx : (x.n:ℚ)*rationalDNFCenterRate x.s r x.k x.edge ≤ x.n :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hq'
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx (by norm_num : (0:ℚ) ≤ 2)) (hb x)) hi
  exact h'.logCap_le_mul total_ge_one

private theorem dnfSweepCutoff_linear (r : ℕ) : ∃ c : ℕ, ∀ x : DNFResourceInput,
    rationalDNFSweepCutoff x.n r (rationalDNFComponentCap x.n x.s r x.k x.edge) x.edge
      (rationalDNFMarkRadius x.s r x.k x.edge) (commonDNFHit x.k x.edge) ≤ c*x.totalScale := by
  let const (a : ℕ) := DNFUniformBound.natural total_ge_one a
  have hn : DNFUniformBound DNFResourceInput.totalScale (fun x => (x.n:ℚ)) :=
    dnfInputSize_total.of_le (fun _ => by positivity) (fun _ => by linarith)
  have hp := (dnfSweepErrorScale_total r).mul (((const 16).mul hn).mul dnfInverseHit_total)
  have h' : DNFUniformBound DNFResourceInput.totalScale (fun x =>
      rationalDNFSweepErrorScale r x.edge (rationalDNFMarkRadius x.s r x.k x.edge)/
        (commonDNFHit x.k x.edge/(16*(x.n:ℚ)))) := by
    convert hp using 1
    funext x
    rw [div_eq_mul_inv,inv_div,div_eq_mul_inv]
    norm_num
  obtain ⟨j,hj⟩ := h'.logCap_le_mul total_ge_one
  obtain ⟨c,hc⟩ := dnfComponentCap_linear r
  let A := naturalDNFLocalMoment r
  let C := dnfLinearScheduleFactor r
  refine ⟨8*r*(A*(C+c*r)+j),fun x => ?_⟩
  have hm := (rationalDNFLinearSchedule_le r x.edge).1.trans
    (Nat.mul_le_mul_left _ (x.logPrecision_le_radiusScale.trans x.radiusScale_le_totalScale))
  unfold rationalDNFSweepCutoff
  calc
    _ ≤ 8*r*(A*(C*x.totalScale+(c*x.totalScale)*r)+j*x.totalScale) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hm (Nat.mul_le_mul_right _ (hc x)))) (hj x))
    _ = _ := by ring

theorem dnfRank_total (r : ℕ) : DNFUniformBound DNFResourceInput.totalScale
    (fun x => (rationalCommonDNFRank x.n x.s r x.k x.edge:ℚ)) := by
  let cR (a : ℕ) := DNFUniformBound.natural radiusPos a
  let cT (a : ℕ) := DNFUniformBound.natural total_ge_one a
  obtain ⟨hShort,hExc⟩ := dnfPreparedSmallCounts_radius r
  have hshort := (hShort.add radiusPos (cR 1)).pow_of_linear (dnfShortDegree_le_radius r)
  have hExcBase := (hExc.mul (cR (1+2^r))).add radiusPos (cR 1)
  have hexc := hExcBase.pow_of_linear (dnfLongDegree_le_radius r)
  have hmass := (cR 3).pow_of_linear (c := dnfLinearScheduleFactor r) (d := fun x => rationalDNFDenseMass r x.edge)
    (fun x => (rationalDNFLinearSchedule_le r x.edge).1.trans (Nat.mul_le_mul_left _ x.logPrecision_le_radiusScale))
  obtain ⟨q,hq⟩ := dnfSweepCutoff_linear r
  let K (x : DNFResourceInput) := rationalDNFComponentCap x.n x.s r x.k x.edge
  let T (x : DNFResourceInput) := rationalDNFSweepCutoff x.n r (K x) x.edge
    (rationalDNFMarkRadius x.s r x.k x.edge) (commonDNFHit x.k x.edge)
  have hcut : DNFUniformBound DNFResourceInput.totalScale (fun x => (2:ℚ)^((dnfClusterWidthFactor r+1)*T x)) := by
    refine ⟨(dnfClusterWidthFactor r+1)*q,fun x => (DyadicBound.basePow _).weaken ?_⟩
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hq x)
  have h := (cT 2).add total_ge_one
    (((((cT 2).mul (dnfTermBound_total.pow 2)).mul ((cT 3).mul hshort)).mul ((cT 3).mul hexc)).mul
      (hcut.mul hmass))
  unfold rationalCommonDNFRank rationalDNFWitnessRank
  simpa only [K,T,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using h

theorem dnfSweepAccuracyInverse_total (r : ℕ) : DNFUniformBound DNFResourceInput.totalScale
    (fun x => (8*(commonDNFHit x.k x.edge/rationalCommonDNFNorm x.s r x.k x.edge))⁻¹) := by
  have h := ((DNFUniformBound.natural total_ge_one 1).mul (dnfWitnessNorm_total r)).mul dnfInverseHit_total
  refine h.of_le (fun x => ?_) (fun x => ?_)
  · obtain ⟨_,hn⟩ := dnfWitnessNorm_total r
    have hp := x.edge_pos
    unfold commonDNFHit
    exact inv_nonneg.mpr (mul_nonneg (by norm_num) (div_nonneg (by positivity) (hn x).nonneg))
  · obtain ⟨_,hn⟩ := dnfWitnessNorm_total r
    have hγ := x.edge_pos
    have hhit : 0 < commonDNFHit x.k x.edge := by unfold commonDNFHit; positivity
    rw [mul_inv,inv_div,div_eq_mul_inv,Nat.cast_one,one_mul]
    exact mul_le_of_le_one_left (mul_nonneg (hn x).nonneg (inv_nonneg.mpr hhit.le)) (by norm_num)

theorem dnfTrialScoreInverse_total (r : ℕ) : DNFUniformBound DNFResourceInput.totalScale
    (fun x => (rationalCommonDNFTrialScore x.s r x.k x.edge)⁻¹) := by
  have h := (DNFUniformBound.natural total_ge_one 64).mul (((dnfWitnessNorm_total r).mul dnfInverseHit_total).pow 2)
  convert h using 1
  funext x
  rw [rationalCommonDNFTrialScore,inv_div,div_eq_mul_inv,← inv_pow,inv_div,div_eq_mul_inv]
  norm_num

end LeanPapers.LowRankCuts
