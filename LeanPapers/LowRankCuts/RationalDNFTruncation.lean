import LeanPapers.LowRankCuts.RationalDNFGraphParameters
import Mathlib.Data.Rat.Floor

/-! Numerical truncation caps obtained using integer logarithms. -/

namespace LeanPapers.LowRankCuts

def rationalDyadicLogCap (q : ℚ) : ℕ := Nat.log 2 ⌈q⌉₊ + 1

theorem rationalDyadicLogCap_pow (q : ℚ) : (q:ℝ) ≤ (2:ℝ)^rationalDyadicLogCap q := by
  have hq : q ≤ (⌈q⌉₊ : ℕ) := Nat.le_ceil q
  have hl := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈q⌉₊).le
  exact (show (q:ℝ) ≤ (⌈q⌉₊:ℕ) by exact_mod_cast hq).trans (by
    unfold rationalDyadicLogCap
    exact_mod_cast hl)

theorem rationalDyadicLogCap_log (q : ℚ) (hq : 0 < (q:ℝ)) :
    Real.log (q:ℝ) ≤ (rationalDyadicLogCap q:ℝ)*Real.log 2 := by
  simpa only [Real.log_pow] using Real.log_le_log hq (rationalDyadicLogCap_pow q)

def rationalDNFWidthCutoff (s : ℕ) (γ : ℚ) : ℕ := rationalDyadicLogCap (((s:ℚ)+1)/γ^12)

theorem dnfWidthCutoff_le_rational (s : ℕ) {γ : ℚ} (hγ : 0 < (γ:ℝ)) :
    dnfWidthCutoff s γ ≤ rationalDNFWidthCutoff s γ := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  have hh := rationalDyadicLogCap_log (((s:ℚ)+1)/γ^12) (by push_cast; positivity)
  push_cast at hh
  exact hh

def rationalDNFLogPrecision (γ : ℚ) : ℕ := rationalDyadicLogCap (1/γ)

theorem rationalDNFLogPrecision_bound {γ : ℚ} (hγ : 0 < (γ:ℝ)) :
    - Real.log (γ:ℝ) ≤ (rationalDNFLogPrecision γ:ℝ) := by
  have h := rationalDyadicLogCap_log (1/γ) (by push_cast; positivity)
  push_cast at h
  rw [one_div,Real.log_inv] at h
  unfold rationalDNFLogPrecision
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))

def rationalDNFDenseMass (r : ℕ) (γ : ℚ) : ℕ := 2*r*(1+5*rationalDNFLogPrecision γ)

theorem dnfDenseMass_le_rational (r : ℕ) {γ : ℚ} (hγ : 0 < (γ:ℝ)) :
    dnfDenseMass r γ ≤ (rationalDNFDenseMass r γ:ℝ) := by
  unfold dnfDenseMass rationalDNFDenseMass
  push_cast
  have h := rationalDNFLogPrecision_bound hγ
  rw [Real.log_div (by norm_num) (pow_ne_zero 5 hγ.ne'),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)

theorem dnfMomentSlope_le_natural (r : ℕ) :
    dnfMomentSlope r ≤ (3:ℝ)^(r*12) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · norm_num [dnfMomentSlope]
  have hR : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ha : (r:ℝ)*(4*Real.exp 1) ≤ ((r*12:ℕ):ℝ) := by
    push_cast
    gcongr
    linarith [Real.exp_one_lt_three]
  have he := Real.exp_le_exp.mpr ha
  have hp (a : ℕ) : Real.exp (a:ℝ) ≤ 3^a := by
    rw [← mul_one (a:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  unfold dnfMomentSlope
  apply (div_le_iff₀ (by linarith : (0:ℝ) < r)).mpr
  refine ((sub_le_self _ zero_le_one).trans (he.trans (hp _))).trans ?_
  exact le_mul_of_one_le_right (by positivity) hR

def rationalDNFShortDegree (r : ℕ) (γ : ℚ) : ℕ :=
  rationalDNFDenseMass r γ * 3^(r*12) + 20*rationalDNFLogPrecision γ

def rationalDNFLongDegree (r : ℕ) (γ : ℚ) : ℕ :=
  rationalDNFDenseMass r γ * (24+3^(r*12)) + 20*rationalDNFLogPrecision γ

theorem dnfShortDegree_le_rational (r : ℕ) {γ : ℚ} (hγ : 0 < (γ:ℝ)) :
    dnfShortDegree r γ ≤ rationalDNFShortDegree r γ := by
  unfold dnfShortDegree rationalDNFShortDegree
  apply Nat.ceil_le.mpr
  push_cast
  have hmass := dnfDenseMass_le_rational r hγ
  have hs := dnfMomentSlope_le_natural r
  have h := mul_le_mul hmass hs (dnfMomentSlope_nonneg r) (by positivity)
  have hlog := rationalDNFLogPrecision_bound hγ
  have hc : 0 ≤ (rationalDNFDenseMass r γ:ℝ)*(3:ℝ)^(r*12) := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) (rationalDNFLogPrecision γ)]

theorem dnfLongDegree_le_rational (r : ℕ) {γ : ℚ} (hγ : 0 < (γ:ℝ)) :
    dnfLongDegree r γ ≤ rationalDNFLongDegree r γ := by
  unfold dnfLongDegree rationalDNFLongDegree
  apply Nat.ceil_le.mpr
  push_cast
  have hmass := dnfDenseMass_le_rational r hγ
  have hs := dnfMomentSlope_le_natural r
  have hs' : 8*Real.exp 1 + dnfMomentSlope r ≤ 24+3^(r*12) := by
    linarith [Real.exp_one_lt_three]
  have h₀ : 0 ≤ 8*Real.exp 1 + dnfMomentSlope r :=
    add_nonneg (by positivity) (dnfMomentSlope_nonneg r)
  have h := mul_le_mul hmass hs' h₀ (by positivity)
  have hlog := rationalDNFLogPrecision_bound hγ
  have hc : 0 ≤ (rationalDNFDenseMass r γ:ℝ)*(24+(3:ℝ)^(r*12)) := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) (rationalDNFLogPrecision γ)]

end LeanPapers.LowRankCuts
