import LeanPapers.LowRankCuts.TribesPrecisionBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! The precision asymptotic for the layer selected in Proposition D.1. -/

namespace LeanPapers.LowRankCuts

open Filter
open scoped Topology Classical
noncomputable section

private abbrev dyadicSize (w : ℕ) : ℝ := (2:ℝ)^w
private abbrev dyadicLog (w : ℕ) : ℝ := Real.log (dyadicSize w)
private abbrev dyadicLogLog (w : ℕ) : ℝ := Real.log (dyadicLog w)
private abbrev precisionLevel (w : ℕ) : ℝ := dyadicLog w/(2*dyadicLogLog w)

/-- The integer layer index selected in D.1 at block count `m = 2^w`. -/
def tribesPrecisionLayer (w : ℕ) : ℕ := ⌊precisionLevel w⌋₊

/-- Half the signed Fourier mass of the layer selected in D.1. -/
def tribesPrecisionError (w : ℕ) : ℝ :=
  tribesFourierLayerMass (2^w) w (tribesPrecisionLayer w)/2

private theorem dyadicSize_tendsto : Tendsto dyadicSize atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private theorem dyadicLog_tendsto : Tendsto dyadicLog atTop atTop :=
  Real.tendsto_log_atTop.comp dyadicSize_tendsto

private theorem dyadicLogLog_tendsto : Tendsto dyadicLogLog atTop atTop :=
  Real.tendsto_log_atTop.comp dyadicLog_tendsto

private theorem precisionLevel_tendsto : Tendsto precisionLevel atTop atTop := by
  have hlog : Tendsto (fun w => dyadicLogLog w/dyadicLog w) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp dyadicLog_tendsto
  have h : Tendsto (fun w => 2*dyadicLogLog w/dyadicLog w) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [mul_zero,mul_div_assoc] using (tendsto_const_nhds (x := (2:ℝ))).mul hlog
    · filter_upwards [dyadicLog_tendsto.eventually_gt_atTop 1] with w hw
      exact div_pos (mul_pos (by norm_num) (Real.log_pos hw)) (zero_lt_one.trans hw)
  simpa only [Pi.inv_def, inv_div] using h.inv_tendsto_nhdsGT_zero

theorem tribesPrecisionLayer_tendsto : Tendsto tribesPrecisionLayer atTop atTop :=
  tendsto_nat_floor_atTop.comp precisionLevel_tendsto

theorem tribesPrecisionLayer_relative :
    Tendsto (fun w => (tribesPrecisionLayer w:ℝ)/precisionLevel w) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp precisionLevel_tendsto

private theorem precisionLayer_log_relative :
    Tendsto (fun w => Real.log (tribesPrecisionLayer w:ℝ)/dyadicLogLog w) atTop (𝓝 1) := by
  have hfrac : Tendsto (fun w => Real.log (Real.log (dyadicLog w))/dyadicLogLog w) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp dyadicLogLog_tendsto
  have hconst := dyadicLogLog_tendsto.const_div_atTop (Real.log 2)
  have hsmall := ((tribesPrecisionLayer_relative.log one_ne_zero).div_atTop dyadicLogLog_tendsto)
  have hMain : Tendsto
      (fun w => 1 - (Real.log 2/dyadicLogLog w + Real.log (Real.log (dyadicLog w))/dyadicLogLog w)
        + Real.log ((tribesPrecisionLayer w:ℝ)/precisionLevel w)/dyadicLogLog w)
      atTop (𝓝 1) := by
    simpa only [add_zero,sub_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (hconst.add hfrac)).add hsmall
  apply hMain.congr'
  filter_upwards [dyadicLog_tendsto.eventually_gt_atTop 1, tribesPrecisionLayer_tendsto.eventually_gt_atTop 0]
    with w hw hk
  have hL : 0 < dyadicLog w := zero_lt_one.trans hw
  have hLL : 0 < dyadicLogLog w := Real.log_pos hw
  have hK : 0 < (tribesPrecisionLayer w:ℝ) := by exact_mod_cast hk
  have hU : 0 < precisionLevel w := div_pos hL (mul_pos (by norm_num) hLL)
  rw [Real.log_div hK.ne' hU.ne']
  have hForm : Real.log (precisionLevel w) =
      dyadicLogLog w - (Real.log 2 + Real.log (dyadicLogLog w)) := by
    unfold precisionLevel
    rw [Real.log_div hL.ne' (mul_pos (by norm_num) hLL).ne', Real.log_mul (by norm_num) hLL.ne']
  rw [hForm]
  field_simp [hLL.ne']
  ring

private theorem precisionLayer_mul_log_tendsto :
    Tendsto (fun w => (tribesPrecisionLayer w:ℝ)*Real.log (tribesPrecisionLayer w:ℝ)/dyadicLog w)
      atTop (𝓝 (1/2)) := by
  have h := (tribesPrecisionLayer_relative.mul precisionLayer_log_relative).div_const 2
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [dyadicLog_tendsto.eventually_gt_atTop 1] with w hw
  have hL : 0 < dyadicLog w := zero_lt_one.trans hw
  have hLL : 0 < dyadicLogLog w := Real.log_pos hw
  simp only [precisionLevel, div_div_eq_mul_div]
  field_simp [hL.ne',hLL.ne']

private theorem precisionLayer_div_log_tendsto :
    Tendsto (fun w => (tribesPrecisionLayer w:ℝ)/dyadicLog w) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun w => (1:ℝ)/2/dyadicLogLog w) atTop (𝓝 0) :=
    dyadicLogLog_tendsto.const_div_atTop (1/2)
  have h := tribesPrecisionLayer_relative.mul hsmall
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [dyadicLog_tendsto.eventually_gt_atTop 1] with w hw
  have hL : 0 < dyadicLog w := zero_lt_one.trans hw
  have hLL : 0 < dyadicLogLog w := Real.log_pos hw
  simp only [precisionLevel, div_div_eq_mul_div]
  field_simp [hL.ne',hLL.ne']

private theorem precisionLayer_eventually_admissible :
    ∀ᶠ w : ℕ in atTop, 0 < w ∧ 0 < tribesPrecisionLayer w ∧ 2*(tribesPrecisionLayer w)^2 ≤ 2^w := by
  have hp : Tendsto (fun w => dyadicLog w^2/dyadicSize w) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp dyadicSize_tendsto
  have hsmall : ∀ᶠ w in atTop, 2*(dyadicLog w^2/dyadicSize w) < (1:ℝ) := by
    have h := (tendsto_const_nhds (x := (2:ℝ))).mul hp
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℕ), tribesPrecisionLayer_tendsto.eventually_gt_atTop 0,
    dyadicLogLog_tendsto.eventually_gt_atTop 1, dyadicLog_tendsto.eventually_gt_atTop 1, hsmall]
    with w hw hk hLL hL hsw
  have hU : 0 ≤ precisionLevel w := div_nonneg (zero_lt_one.trans hL).le (by linarith)
  have hK : (tribesPrecisionLayer w:ℝ) ≤ dyadicLog w := by
    calc
      _ ≤ precisionLevel w := Nat.floor_le hU
      _ ≤ _ := by
        apply (div_le_iff₀ (by linarith : 0 < 2*dyadicLogLog w)).mpr
        exact le_mul_of_one_le_right (zero_lt_one.trans hL).le (by linarith)
  have hs := (div_lt_iff₀ (by positivity : 0 < dyadicSize w)).mp (by
    simpa only [mul_div_assoc] using hsw : 2*dyadicLog w^2/dyadicSize w < 1)
  have hb : (2:ℝ)*(tribesPrecisionLayer w:ℝ)^2 ≤ dyadicSize w := by
    have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2
    linarith only [hSq,hs]
  change (2:ℝ)*(tribesPrecisionLayer w:ℝ)^2 ≤ (2:ℝ)^w at hb
  exact ⟨hw,hk,by exact_mod_cast hb⟩

private theorem precisionLayer_log_factorial_tendsto :
    Tendsto (fun w => Real.log ((tribesPrecisionLayer w).factorial:ℝ)/dyadicLog w) atTop (𝓝 (1/2)) := by
  have hlow := (precisionLayer_mul_log_tendsto.sub precisionLayer_div_log_tendsto).add
    (dyadicLog_tendsto.const_div_atTop (Real.log (2*Real.pi)/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero,add_zero] using hlow) precisionLayer_mul_log_tendsto
  · filter_upwards [tribesPrecisionLayer_tendsto.eventually_gt_atTop 0,
      dyadicLog_tendsto.eventually_gt_atTop 1] with w hk hL
    let n := tribesPrecisionLayer w
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hk)
    have hSt := Stirling.le_log_factorial_stirling hk.ne'
    have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn
    rw [← sub_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith only [hSt,hlog]
  · filter_upwards [dyadicLog_tendsto.eventually_gt_atTop 1] with w hL
    let n := tribesPrecisionLayer w
    have hf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    apply div_le_div_of_nonneg_right _ (by linarith)
    simpa only [Real.log_pow] using Real.log_le_log (by positivity : (0:ℝ) < n.factorial) hf

/-- In the dyadic balance, the specified half-layer tolerance is
`m^(-1/2+o(1))`, expressed as convergence of its logarithmic exponent. -/
theorem dyadicTribesPrecisionError_log_tendsto :
    Tendsto (fun w => Real.log (tribesPrecisionError w)/Real.log ((2:ℝ)^w)) atTop (𝓝 (-(1/2))) := by
  have hlo := (dyadicLog_tendsto.const_div_atTop (-4)).sub precisionLayer_log_factorial_tendsto
  have hhi := (dyadicLog_tendsto.const_div_atTop (Real.log 2)).sub precisionLayer_log_factorial_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [zero_sub] using hlo) (by simpa only [zero_sub] using hhi)
  · filter_upwards [precisionLayer_eventually_admissible,dyadicLog_tendsto.eventually_gt_atTop 1]
      with w ⟨hw,hk,hks⟩ hL
    let n := tribesPrecisionLayer w
    have hf : 0 < (n.factorial:ℝ) := by positivity
    have hB := (dyadicTribesLayerMass_factorial_bounds w n hw hk hks).1
    have hb : Real.exp (-4) ≤ tribesPrecisionError w * (n.factorial:ℝ) := by
      unfold tribesPrecisionError
      linarith only [hB]
    have he : 0 < tribesPrecisionError w :=
      pos_of_mul_pos_left ((Real.exp_pos _).trans_le hb) hf.le
    have hlog := Real.log_le_log (Real.exp_pos (-4)) hb
    rw [Real.log_exp,Real.log_mul he.ne' hf.ne'] at hlog
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hlog]) (by linarith)
  · filter_upwards [precisionLayer_eventually_admissible,dyadicLog_tendsto.eventually_gt_atTop 1]
      with w ⟨hw,hk,hks⟩ hL
    let n := tribesPrecisionLayer w
    have hf : 0 < (n.factorial:ℝ) := by positivity
    obtain ⟨hB₀,hB₁⟩ := dyadicTribesLayerMass_factorial_bounds w n hw hk hks
    have hb₀ : Real.exp (-4) ≤ tribesPrecisionError w * (n.factorial:ℝ) := by
      unfold tribesPrecisionError
      linarith only [hB₀]
    have hb₁ : tribesPrecisionError w*(n.factorial:ℝ) ≤ 2 := by
      unfold tribesPrecisionError
      linarith only [hB₁]
    have he : 0 < tribesPrecisionError w :=
      pos_of_mul_pos_left ((Real.exp_pos _).trans_le hb₀) hf.le
    have hlog := Real.log_le_log (mul_pos he hf) hb₁
    rw [Real.log_mul he.ne' hf.ne'] at hlog
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hlog]) (by linarith)

/-- At the D.1 half-layer tolerance, the number of Walsh coefficients is
eventually at least `m^(log m / (16 log log m))`, stated on the logarithmic
scale to avoid a conversion to real powers. -/
theorem dyadicTribesPrecision_log_support_lower :
    ∀ᶠ w : ℕ in atTop, ∀ (q : ℕ) (g : Cube (Fin (2^w) × Fin w) → ℝ),
      (Finset.univ.filter (fun s => walshCoeff g s ≠ 0)).card ≤ q →
      l2Sq (fun x => tribesSigned x-g x) ≤ tribesPrecisionError w →
      (Real.log ((2:ℝ)^w))^2/(16*Real.log (Real.log ((2:ℝ)^w))) ≤ Real.log (q:ℝ) := by
  have hRel : ∀ᶠ w in atTop, (1:ℝ)/2 < (tribesPrecisionLayer w:ℝ)/precisionLevel w :=
    tribesPrecisionLayer_relative.eventually (lt_mem_nhds (by norm_num))
  have hLarge : ∀ᶠ w in atTop, 8*Real.log 2 ≤ dyadicLog w*precisionLevel w := by
    filter_upwards [dyadicLog_tendsto.eventually_ge_atTop (max 0 (8*Real.log 2)),
      precisionLevel_tendsto.eventually_ge_atTop 1] with w hl hu
    exact ((le_max_right _ _).trans hl).trans
      (le_mul_of_one_le_right ((le_max_left _ _).trans hl) hu)
  filter_upwards [precisionLayer_eventually_admissible, hRel, hLarge,
    dyadicLog_tendsto.eventually_gt_atTop 1, dyadicSize_tendsto.eventually_ge_atTop 3]
    with w ⟨hw,hk,hks⟩ hrel hlarge hL hM q g hg herr
  let m : ℕ := 2^w
  let k := tribesPrecisionLayer w
  have hm : (m:ℝ) = dyadicSize w := by simp [m,dyadicSize]
  have hmb : 1 ≤ m := by
    have hM' : (1:ℝ) ≤ m := by rw [hm]; linarith
    exact_mod_cast hM'
  have hm1 : (((m-1:ℕ):ℝ)) = dyadicSize w-1 := by rw [Nat.cast_sub hmb,Nat.cast_one,hm]
  have hb : 0 < (((m-1:ℕ):ℝ)) := by rw [hm1]; linarith
  have hsq : dyadicSize w ≤ (((m-1:ℕ):ℝ))^2 := by
    rw [hm1]
    nlinarith only [mul_nonneg (show 0 ≤ dyadicSize w by positivity) (show 0 ≤ dyadicSize w - 3 by linarith)]
  have hlog2 : dyadicLog w/2 ≤ Real.log (((m-1:ℕ):ℝ)) := by
    have h := Real.log_le_log (by positivity : 0 < dyadicSize w) hsq
    simp only [Real.log_pow, Nat.cast_ofNat] at h
    change Real.log ((2:ℝ)^w)/2 ≤ _
    rw [Real.log_pow]
    linarith only [h]
  have hN := tribes_halfLayer_requires_coefficients m w k q hw hk g hg herr
  have hkm : k ≤ m := by
    have hb' : 1 ≤ k := hk
    have hh : k*1 ≤ k*k := Nat.mul_le_mul_left k hb'
    change 2*k^2 ≤ m at hks
    nlinarith only [hh,hks]
  have hCard := (dyadicTribesLayer_card_bounds w k hkm).1
  rw [tribesFourierLayer_card] at hCard
  have hCast : (((m-1:ℕ):ℝ))^k ≤ ((m.choose k*(m-1)^k:ℕ):ℝ) := by exact_mod_cast hCard
  have hq : (((m-1:ℕ):ℝ))^k/2 ≤ q :=
    (div_le_div_of_nonneg_right hCast (by norm_num)).trans hN
  have hLog := Real.log_le_log (div_pos (pow_pos hb _) (by norm_num)) hq
  rw [Real.log_div (pow_ne_zero _ hb.ne') (by norm_num),Real.log_pow] at hLog
  have hLpos := zero_lt_one.trans hL
  have hLL := Real.log_pos hL
  have hUpos : 0 < precisionLevel w := div_pos hLpos (mul_pos (by norm_num) hLL)
  have hkLarge : (precisionLevel w)/2 ≤ (k:ℝ) := by
    have hh := (lt_div_iff₀ hUpos).mp hrel
    linarith only [hh]
  have hmul : (dyadicLog w*precisionLevel w)/4 ≤ (k:ℝ)*dyadicLog w/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hkLarge hLpos.le]
  change dyadicLog w^2/(16*dyadicLogLog w) ≤ Real.log (q:ℝ)
  calc
    _ = (dyadicLog w*precisionLevel w)/8 := by
      unfold precisionLevel
      field_simp [hLL.ne']
      norm_num
    _ ≤ (dyadicLog w*precisionLevel w)/4 - Real.log 2 := by linarith only [hlarge]
    _ ≤ (k:ℝ)*dyadicLog w/2 - Real.log 2 := sub_le_sub_right hmul _
    _ ≤ (k:ℝ)*Real.log (((m-1:ℕ):ℝ)) - Real.log 2 := by
      rw [mul_div_assoc]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)) _
    _ ≤ _ := hLog

end
end LeanPapers.LowRankCuts
