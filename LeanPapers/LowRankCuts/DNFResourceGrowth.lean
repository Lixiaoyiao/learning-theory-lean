import LeanPapers.LowRankCuts.DNFDyadicBounds

/-! Uniform dyadic growth of the executable energy and bag schedules. -/

namespace LeanPapers.LowRankCuts

structure DNFResourceInput where
  n : ℕ
  s : ℕ
  k : ℕ
  edge : ℚ
  edge_pos : 0 < edge

def DNFResourceInput.logPrecision (x : DNFResourceInput) : ℕ := rationalDNFLogPrecision x.edge

def DNFResourceInput.radiusScale (x : DNFResourceInput) : ℕ := dnfRadiusScale x.s x.k x.edge

def DNFResourceInput.totalScale (x : DNFResourceInput) : ℕ := dnfResourceScale x.n x.s x.k x.edge

theorem DNFResourceInput.logPrecision_le_radiusScale (x : DNFResourceInput) :
    x.logPrecision ≤ x.radiusScale := by
  unfold DNFResourceInput.logPrecision DNFResourceInput.radiusScale dnfRadiusScale
  omega

theorem DNFResourceInput.radiusScale_pos (x : DNFResourceInput) : 0 < x.radiusScale := by
  unfold DNFResourceInput.radiusScale dnfRadiusScale
  omega

theorem DNFResourceInput.radiusSquare_le_totalScale (x : DNFResourceInput) :
    x.radiusScale^2 ≤ x.totalScale := Nat.le_add_right _ _

theorem DNFResourceInput.radiusScale_le_totalScale (x : DNFResourceInput) : x.radiusScale ≤ x.totalScale := by
  have hp : x.radiusScale ≤ x.radiusScale*x.radiusScale := Nat.le_mul_of_pos_right _ x.radiusScale_pos
  exact (by simpa only [pow_two] using hp : x.radiusScale ≤ x.radiusScale^2).trans x.radiusSquare_le_totalScale

def DNFUniformBound (scale : DNFResourceInput → ℕ) (f : DNFResourceInput → ℚ) : Prop :=
  ∃ c : ℕ, ∀ x, DyadicBound (f x) (c*scale x)

namespace DNFUniformBound

variable {scale : DNFResourceInput → ℕ} {f g : DNFResourceInput → ℚ}

theorem of_le (hg : DNFUniformBound scale g) (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    DNFUniformBound scale f := by
  obtain ⟨c,hc⟩ := hg
  exact ⟨c, fun x => DyadicBound.of_le (hf x) (h x) (hc x)⟩

theorem transfer {target : DNFResourceInput → ℕ} (hf : DNFUniformBound scale f)
    (h : ∀ x, scale x ≤ target x) : DNFUniformBound target f := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨c, fun x => (hc x).weaken (Nat.mul_le_mul_left _ (h x))⟩

theorem natural (h : ∀ x, 1 ≤ scale x) (a : ℕ) : DNFUniformBound scale (fun _ => (a:ℚ)) :=
  ⟨a, fun x => (DyadicBound.natural a).weaken (by simpa using Nat.mul_le_mul_left a (h x))⟩

theorem add (h : ∀ x, 1 ≤ scale x) (hf : DNFUniformBound scale f) (hg : DNFUniformBound scale g) :
    DNFUniformBound scale (fun x => f x+g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun x => ((ha x).add (hb x)).weaken ?_⟩
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add_left (h x) _

theorem mul (hf : DNFUniformBound scale f) (hg : DNFUniformBound scale g) :
    DNFUniformBound scale (fun x => f x*g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b, fun x => by rw [Nat.add_mul]; exact (ha x).mul (hb x)⟩

theorem pow (hf : DNFUniformBound scale f) (d : ℕ) : DNFUniformBound scale (fun x => (f x)^d) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*d,fun x => by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using (ha x).pow d⟩

theorem logCap_le_mul (hf : DNFUniformBound scale f) (h : ∀ x, 1 ≤ scale x) :
    ∃ c : ℕ, ∀ x, rationalDyadicLogCap (f x) ≤ c*scale x := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨c+1,fun x => (hc x).logCap_le.trans ?_⟩
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add_left (h x) _

theorem pow_of_linear {d : DNFResourceInput → ℕ} (hf : DNFUniformBound DNFResourceInput.radiusScale f)
    {c : ℕ} (hd : ∀ x, d x ≤ c*x.radiusScale) : DNFUniformBound DNFResourceInput.totalScale (fun x => (f x)^d x) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*c,fun x => ((ha x).pow (d x)).weaken ?_⟩
  calc
    _ ≤ (a*x.radiusScale)*(c*x.radiusScale) := Nat.mul_le_mul_left _ (hd x)
    _ = (a*c)*x.radiusScale^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ x.radiusSquare_le_totalScale

end DNFUniformBound

private theorem radius_ge_one (x : DNFResourceInput) : 1 ≤ x.radiusScale := x.radiusScale_pos

theorem total_ge_one (x : DNFResourceInput) : 1 ≤ x.totalScale :=
  x.radiusScale_pos.trans_le x.radiusScale_le_totalScale

theorem dnfInverseEdge_radius : DNFUniformBound DNFResourceInput.radiusScale (fun x => 1/x.edge) := by
  refine ⟨1,fun x => ?_⟩
  rw [one_mul]
  exact (DyadicBound.logCap (q := 1/x.edge) (by have := x.edge_pos; positivity)).weaken
    x.logPrecision_le_radiusScale

theorem dnfInputSize_total : DNFUniformBound DNFResourceInput.totalScale (fun x => (x.n:ℚ)+1) := by
  refine ⟨1,fun x => ?_⟩
  rw [one_mul]
  exact (DyadicBound.logCap (q := (x.n:ℚ)+1) (by positivity)).weaken (Nat.le_add_left _ _)

theorem dnfTermBound_total : DNFUniformBound DNFResourceInput.totalScale (fun x => (x.s:ℚ)+1) := by
  refine ⟨1,fun x => ?_⟩
  rw [one_mul]
  have hx : dnfWidthInputLog x.s < (Nat.sqrt (x.k+dnfWidthInputLog x.s)+1)^2 := by
    exact (Nat.le_add_left _ _).trans_lt (Nat.lt_succ_sqrt' _)
  have h : dnfWidthInputLog x.s ≤ x.radiusScale^2 := hx.le.trans
    (Nat.pow_le_pow_left (by unfold DNFResourceInput.radiusScale dnfRadiusScale; omega) 2)
  exact (DyadicBound.logCap (q := (x.s:ℚ)+1) (by positivity)).weaken (h.trans x.radiusSquare_le_totalScale)

private theorem dnfLogPrecision_radius :
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (x.logPrecision:ℚ)) := by
  refine ⟨1,fun x => ?_⟩
  rw [one_mul]
  exact (DyadicBound.natural _).weaken x.logPrecision_le_radiusScale

private theorem dnfSmallArguments_radius (x : DNFResourceInput) :
    DyadicBound ((x.k:ℚ)+1) (2*x.radiusScale) ∧
    DyadicBound ((dnfWidthInputLog x.s:ℚ)+1) (2*x.radiusScale) := by
  have hx : x.k+dnfWidthInputLog x.s < (Nat.sqrt (x.k+dnfWidthInputLog x.s)+1)^2 := Nat.lt_succ_sqrt' _
  have hU : Nat.sqrt (x.k+dnfWidthInputLog x.s)+1 ≤ x.radiusScale := by
    unfold DNFResourceInput.radiusScale dnfRadiusScale
    omega
  have hh := (Nat.le_of_lt_succ (show x.k+dnfWidthInputLog x.s+1 < x.radiusScale^2+1 by
    have h := hx.trans_le (Nat.pow_le_pow_left hU 2)
    omega))
  have ht := (DyadicBound.natural x.radiusScale).pow 2
  rw [Nat.mul_comm] at ht
  have hk : x.k+1 ≤ x.radiusScale^2 := by omega
  have hs : dnfWidthInputLog x.s+1 ≤ x.radiusScale^2 := by omega
  refine ⟨ht.of_le (by positivity) ?_, ht.of_le (by positivity) ?_⟩
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
      (show ((x.k+1:ℕ):ℚ) ≤ ((x.radiusScale^2:ℕ):ℚ) from Nat.cast_le.mpr hk)
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
      (show ((dnfWidthInputLog x.s+1:ℕ):ℚ) ≤ ((x.radiusScale^2:ℕ):ℚ) from Nat.cast_le.mpr hs)

theorem dnfLinearSchedule_radius (r : ℕ) :
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFDenseMass r x.edge:ℚ)) ∧
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFShortDegree r x.edge:ℚ)) ∧
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFLongDegree r x.edge:ℚ)) ∧
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFShortWidth r x.edge:ℚ)) := by
  have h := (DNFUniformBound.natural radius_ge_one (dnfLinearScheduleFactor r)).mul dnfLogPrecision_radius
  refine ⟨h.of_le (fun _ => by positivity) (fun x => ?_),h.of_le (fun _ => by positivity) (fun x => ?_),
    h.of_le (fun _ => by positivity) (fun x => ?_),h.of_le (fun _ => by positivity) (fun x => ?_)⟩
  all_goals unfold DNFResourceInput.logPrecision
  · exact_mod_cast (rationalDNFLinearSchedule_le r x.edge).1
  · exact_mod_cast (rationalDNFLinearSchedule_le r x.edge).2.1
  · exact_mod_cast (rationalDNFLinearSchedule_le r x.edge).2.2.1
  · exact_mod_cast (rationalDNFLinearSchedule_le r x.edge).2.2.2

theorem dnfWidth_radius (r : ℕ) :
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFWidth x.s r x.edge:ℚ)) := by
  have hs : DNFUniformBound DNFResourceInput.radiusScale (fun x => (dnfWidthInputLog x.s:ℚ)+1) :=
    ⟨2,fun x => (dnfSmallArguments_radius x).2⟩
  have h := hs.add radius_ge_one ((DNFUniformBound.natural radius_ge_one 12).mul dnfLogPrecision_radius)
  have hh : DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFWidthCutoff x.s x.edge:ℚ)) := by
    refine h.of_le (fun _ => by positivity) (fun x => ?_)
    have he := rationalDNFWidthCutoff_le_log x.s x.edge_pos
    have h : (rationalDNFWidthCutoff x.s x.edge:ℚ) ≤
        ((dnfWidthInputLog x.s+12*rationalDNFLogPrecision x.edge+1:ℕ):ℚ) := Nat.cast_le.mpr he
    push_cast at h
    unfold DNFResourceInput.logPrecision
    norm_num only [Nat.cast_ofNat]
    linarith
  simpa only [rationalDNFWidth,Nat.cast_mul] using (DNFUniformBound.natural radius_ge_one r).mul hh

theorem dnfGraphDegree_radius (r : ℕ) :
    DNFUniformBound DNFResourceInput.radiusScale (fun x => (rationalDNFDegree x.s r x.k x.edge:ℚ)+1) := by
  obtain ⟨_,h1,h2,h3⟩ := dnfLinearSchedule_radius r
  have hk : DNFUniformBound DNFResourceInput.radiusScale (fun x => (x.k:ℚ)+1) := ⟨2,fun x => (dnfSmallArguments_radius x).1⟩
  simpa only [rationalDNFDegree,Nat.cast_add,Nat.cast_mul,add_assoc] using
    ((h1.mul h3).add radius_ge_one (h2.mul (dnfWidth_radius r))).add radius_ge_one hk

theorem dnfGraphMomentBound_radius (r : ℕ) :
    DNFUniformBound DNFResourceInput.radiusScale (fun x => rationalDNFGraphMomentBound r x.edge) := by
  have h := ((DNFUniformBound.natural radius_ge_one 2).mul (dnfInverseEdge_radius.pow 5)).pow (dnfGraphMomentExponent r)
  simpa only [rationalDNFGraphMomentBound,Nat.cast_ofNat,div_pow,one_pow,← div_eq_mul_one_div] using h

theorem dnfGraphTargetInverseBound_radius (r : ℕ) :
    DNFUniformBound DNFResourceInput.radiusScale
      (fun x => dnfGraphTargetInverseBound x.edge (rationalDNFGraphMomentBound r x.edge)) := by
  have h := ((DNFUniformBound.natural radius_ge_one 64).mul (dnfGraphMomentBound_radius r)).mul dnfInverseEdge_radius
  simpa only [dnfGraphTargetInverseBound,Nat.cast_ofNat,← div_eq_mul_one_div] using
    (DNFUniformBound.natural radius_ge_one 2).mul (h.pow 2)

theorem dnfMarkRadius_radius (r : ℕ) :
    DNFUniformBound DNFResourceInput.radiusScale (fun x => rationalDNFMarkRadius x.s r x.k x.edge) := by
  let const (a : ℕ) := DNFUniformBound.natural radius_ge_one a
  have hd := (((const r).mul (dnfWidth_radius r)).add radius_ge_one (const 1))
  have hD := dnfGraphDegree_radius r
  have ht := (const 1).add radius_ge_one ((dnfGraphTargetInverseBound_radius r).mul (((const 32).mul hD).mul hd))
  have hX := (((const 8).mul hD).mul ht).add radius_ge_one (const 2)
  have h := (const 32).mul ((hX.pow 2).add radius_ge_one (const 1))
  refine h.of_le (fun x => ?_) (fun x => ?_)
  · unfold rationalDNFMarkRadius rationalDNFCenterRate
    positivity
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using rationalDNFMarkRadius_le x.s r x.k x.edge_pos

theorem dnfGraphSamples_total (r : ℕ) :
    DNFUniformBound DNFResourceInput.totalScale (fun x => (rationalCommonDNFGraphSamples x.n x.s r x.k x.edge:ℚ)) := by
  let const (a : ℕ) := DNFUniformBound.natural total_ge_one a
  have hn : DNFUniformBound DNFResourceInput.totalScale (fun x => (x.n:ℚ)) :=
    dnfInputSize_total.of_le (fun _ => by positivity) (fun _ => by linarith)
  have hs := hn.pow 2
  have hT := (dnfGraphTargetInverseBound_radius r).transfer DNFResourceInput.radiusScale_le_totalScale
  have hη := hT.mul ((const 8).mul (hs.add total_ge_one (const 1)))
  have h := (((const 4).mul (hn.add total_ge_one hs)).mul (hη.pow 2)).add total_ge_one (const 2)
  exact h.of_le (fun _ => by positivity) (fun x => by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using rationalCommonDNFGraphSamples_le x.n x.s r x.k x.edge_pos)

end LeanPapers.LowRankCuts
