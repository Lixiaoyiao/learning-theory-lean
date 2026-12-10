import LeanPapers.LowRankCuts.DNFGraphParameters
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Computable rational thresholds for the energy graph and a common
integer-exponent upper bound for its fourth-moment constant. -/

namespace LeanPapers.LowRankCuts

def rationalDNFGraphNoise (D : ℕ) : ℚ := 1 - 1 / (8*((D:ℚ)+1))

def rationalDNFGraphTarget (γ B α : ℚ) (D : ℕ) : ℚ :=
  (γ/(64*B))^2 * (α^2)^D

def rationalDNFGraphThreshold (γ B α : ℚ) (D d : ℕ) : ℚ :=
  min 1 (rationalDNFGraphTarget γ B α D * (1-α)/(4*((d:ℚ)+1)))

def rationalDNFGraphPrecision (γ B α : ℚ) (D n : ℕ) : ℚ :=
  rationalDNFGraphTarget γ B α D/(8*((n:ℚ)^2+1))

theorem rationalDNFGraphNoise_cast (D : ℕ) :
    (rationalDNFGraphNoise D:ℝ) = dnfGraphNoise D := by
  simp [rationalDNFGraphNoise,dnfGraphNoise]

theorem rationalDNFGraphTarget_cast (γ B α : ℚ) (D : ℕ) :
    (rationalDNFGraphTarget γ B α D:ℝ) = dnfGraphEnergyTarget γ B α D := by
  simp [rationalDNFGraphTarget,dnfGraphEnergyTarget]

theorem rationalDNFGraphThreshold_cast (γ B α : ℚ) (D d : ℕ) :
    (rationalDNFGraphThreshold γ B α D d:ℝ) = dnfGraphThreshold γ B α D d := by
  simp [rationalDNFGraphThreshold,dnfGraphThreshold,Rat.cast_min,rationalDNFGraphTarget_cast]

theorem rationalDNFGraphPrecision_cast (γ B α : ℚ) (D n : ℕ) :
    (rationalDNFGraphPrecision γ B α D n:ℝ) = dnfGraphPrecision γ B α D n := by
  simp [rationalDNFGraphPrecision,dnfGraphPrecision,rationalDNFGraphTarget_cast]

def dnfGraphMomentExponent (r : ℕ) : ℕ := 2^r * 3^(r*(8*2^r))

def rationalDNFGraphMomentBound (r : ℕ) (γ : ℚ) : ℚ :=
  (2/γ^5)^dnfGraphMomentExponent r

theorem dnfIndependentL4_le_rationalBound (r : ℕ) {γ : ℚ}
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) :
    dnfIndependentL4 r γ ≤ (rationalDNFGraphMomentBound r γ:ℝ) := by
  let x : ℝ := 2/(γ:ℝ)^5
  let L : ℕ := r*(8*2^r)
  have hx : 1 ≤ x := by
    unfold x
    exact (le_div_iff₀ (pow_pos hγ 5)).mpr (by
      have hp : (γ:ℝ)^5 ≤ 1 := by simpa using pow_le_pow_left₀ hγ.le hγ₁ 5
      linarith)
  have hrhs : (rationalDNFGraphMomentBound r γ:ℝ) = x^dnfGraphMomentExponent r := by
    simp [rationalDNFGraphMomentBound,x]
  rw [hrhs]
  by_cases hr : r = 0
  · subst r
    simp [dnfIndependentL4, dnfGraphMomentExponent, hx]
  have hrp : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hL : (r:ℝ)*(4*dnfEnvelopeNorm r) = (L:ℝ) := by
    unfold L dnfEnvelopeNorm
    push_cast
    ring
  have hExp : Real.exp (L:ℝ) ≤ 3^L := by
    rw [← mul_one (L:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  rw [dnfIndependentL4,hL,← Real.exp_log (lt_of_lt_of_le zero_lt_one hx),← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hfactor : 0 ≤ (2:ℝ)^r*Real.log x := by
    exact mul_nonneg (by positivity) (Real.log_nonneg hx)
  have hscaled : (Real.exp (L:ℝ)-1)/2 ≤ 3^L := by
    linarith [pow_nonneg (show 0 ≤ (3:ℝ) by norm_num) L]
  have hm := mul_le_mul_of_nonneg_left hscaled hfactor
  have he : dnfEnvelopeMass r γ * (Real.exp (L:ℝ)-1)/(4*(r:ℝ)) =
      ((2:ℝ)^r*Real.log x)*((Real.exp (L:ℝ)-1)/2) := by
    unfold dnfEnvelopeMass dnfDenseMass x
    field_simp [hrp.ne']
    ring
  rw [he]
  change _ ≤ (dnfGraphMomentExponent r:ℝ)*Real.log x
  unfold dnfGraphMomentExponent
  push_cast
  convert hm using 1
  ring

end LeanPapers.LowRankCuts
