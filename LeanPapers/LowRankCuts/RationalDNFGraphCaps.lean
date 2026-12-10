import LeanPapers.LowRankCuts.RationalDNFTruncation

/-! Executable degree and width caps for the observed energy graph. -/

namespace LeanPapers.LowRankCuts

def dnfGraphConjugate (r : ℕ) : ℕ := 4*(2^(r+1)*(r+1))+1

def dnfGraphDependentExponent (r : ℕ) : ℕ :=
  (2*2^r)*3^(r*(8*2^r)*dnfGraphConjugate r)

def dnfGraphDependentCoefficient (r : ℕ) : ℕ :=
  (2*2^r)^2 * dnfDependencyDegreeFactor r * (4*dnfGraphConjugate r) * (2*r)

def rationalDNFShortWidth (r : ℕ) (γ : ℚ) : ℕ :=
  r+1 + (4*dnfGraphConjugate r)*((dnfGraphDependentCoefficient r+1) +
    (dnfGraphDependentExponent r+1)*(1+5*rationalDNFLogPrecision γ) +
    20*rationalDNFLogPrecision γ)

theorem dnfMomentQ_eq_natural (r : ℕ) : dnfMomentQ r = dnfGraphConjugate r := by
  let M : ℝ := (2:ℝ)^(r+1)*((r:ℝ)+1)
  have hM : 0 < M := by unfold M; positivity
  have hd : dnfCloseThreshold r = 1/M := by unfold dnfCloseThreshold M; ring
  unfold dnfMomentQ dnfMomentP dnfGraphConjugate
  rw [hd]
  push_cast
  change (1+(1/M)/4)/(1+(1/M)/4-1) = 4*M+1
  rw [show 1+(1/M)/4-1 = (1/M)/4 by ring]
  field_simp [hM.ne']

theorem dnfMaskDecay_eq_div (r : ℕ) : dnfMaskDecay r = Real.log 2/(dnfGraphConjugate r:ℝ) := by
  let M : ℝ := (2:ℝ)^(r+1)*((r:ℝ)+1)
  have hM : 0 < M := by unfold M; positivity
  have h4 : 0 < 4*M+1 := by positivity
  have hd : dnfCloseThreshold r = 1/M := by unfold dnfCloseThreshold M; ring
  unfold dnfMaskDecay dnfUnionGain dnfMomentP dnfGraphConjugate
  rw [hd]
  push_cast
  change Real.log 2*((1+(1/M)/2)/(1+(1/M)/4)-1) = Real.log 2/(4*M+1)
  have hP : 0 < 1+(1/M)/4 := by positivity
  field_simp [hM.ne',h4.ne',hP.ne']
  ring

theorem dnfMaskDecay_inverse_bound (r : ℕ) :
    2/dnfMaskDecay r ≤ (4:ℝ)*dnfGraphConjugate r := by
  have hl : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn : 0 < (dnfGraphConjugate r:ℝ) := by unfold dnfGraphConjugate; positivity
  rw [dnfMaskDecay_eq_div,div_div_eq_mul_div]
  apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
  nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hl)]

private theorem dependentEnvelope_bound (r : ℕ) {γ : ℚ} (hr : 0 < r)
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) :
    dnfDependentPrefactor r γ ≤
      (dnfGraphDependentCoefficient r:ℝ)*(2/(γ:ℝ)^5)^(dnfGraphDependentExponent r+1) := by
  let x : ℝ := 2/(γ:ℝ)^5
  let Q := dnfGraphConjugate r
  let L := r*(8*2^r)*Q
  have hx : 1 ≤ x := by
    unfold x
    apply (le_div_iff₀ (pow_pos hγ 5)).mpr
    have hp : (γ:ℝ)^5 ≤ 1 := by simpa using pow_le_pow_left₀ hγ.le hγ₁ 5
    linarith
  have hQ : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by unfold Q dnfGraphConjugate; omega)
  have hrp : (0:ℝ) < r := by exact_mod_cast hr
  have hl : (r:ℝ)*(4*dnfMomentQ r*dnfEnvelopeNorm r) = (L:ℝ) := by
    rw [dnfMomentQ_eq_natural]
    unfold L Q dnfEnvelopeNorm
    push_cast
    ring
  have hExp : Real.exp (L:ℝ) ≤ 3^L := by
    rw [← mul_one (L:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  let a := dnfEnvelopeMass r γ * (Real.exp (L:ℝ)-1)/(r:ℝ)
  have ha : 0 ≤ a := by
    unfold a dnfEnvelopeMass
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (dnfDenseMass_nonneg r hγ hγ₁))
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))) hrp.le
  have hab : (Real.exp a)^(1/(Q:ℝ)) ≤ x^dnfGraphDependentExponent r := by
    calc
      _ ≤ Real.exp a := by
        conv_rhs => rw [← Real.rpow_one (Real.exp a)]
        exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp_iff.mpr ha)
          ((div_le_one₀ (by linarith)).mpr hQ)
      _ ≤ x^dnfGraphDependentExponent r := by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hx),← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have he : a = ((2*2^r)*Real.log x)*(Real.exp (L:ℝ)-1) := by
          unfold a dnfEnvelopeMass dnfDenseMass x
          field_simp [hrp.ne']
        rw [he]
        have hf : 0 ≤ (2*2^r)*Real.log x := mul_nonneg (by positivity) (Real.log_nonneg hx)
        have hh := mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hExp) hf
        unfold dnfGraphDependentExponent
        push_cast
        change _ ≤ (2*2^r * 3^L)*Real.log x
        linarith only [hh]
  have hdense : dnfDenseMass r γ ≤ (2*(r:ℝ))*x := by
    change 2*(r:ℝ)*Real.log x ≤ 2*(r:ℝ)*x
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith : 0 < x) |>.trans
      (by linarith)) (by positivity)
  unfold dnfDependentPrefactor
  rw [hl,dnfMomentQ_eq_natural]
  change (Real.exp a)^(1/(Q:ℝ)) * (dnfEnvelopeNorm r^2*(dnfDependencyDegreeFactor r:ℝ)*
    (2/dnfMaskDecay r))*dnfDenseMass r γ ≤ _
  have hmul₀ : 0 ≤ dnfEnvelopeNorm r^2*(dnfDependencyDegreeFactor r:ℝ)*(2/dnfMaskDecay r) :=
    mul_nonneg (by positivity) (div_nonneg zero_le_two (dnfMoment_exponents r).2.2.le)
  have hmul := mul_le_mul_of_nonneg_left (dnfMaskDecay_inverse_bound r)
    (show 0 ≤ dnfEnvelopeNorm r^2*(dnfDependencyDegreeFactor r:ℝ) by positivity)
  refine (mul_le_mul (mul_le_mul hab hmul hmul₀ (by positivity)) hdense
    (dnfDenseMass_nonneg r hγ hγ₁) (by positivity)).trans_eq ?_
  unfold dnfGraphDependentCoefficient dnfEnvelopeNorm
  push_cast
  change _ = _ * x^(dnfGraphDependentExponent r+1)
  rw [pow_succ]
  ring

theorem dnfShortWidth_le_rational (r : ℕ) {γ : ℚ} (hr : 0 < r)
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) :
    dnfShortWidth r γ ≤ rationalDNFShortWidth r γ := by
  let x : ℝ := 2/(γ:ℝ)^5
  let P := dnfGraphDependentExponent r+1
  let C := dnfGraphDependentCoefficient r
  let L := rationalDNFLogPrecision γ
  have hx : 1 ≤ x := by
    unfold x
    apply (le_div_iff₀ (pow_pos hγ 5)).mpr
    have hp : (γ:ℝ)^5 ≤ 1 := by simpa using pow_le_pow_left₀ hγ.le hγ₁ 5
    linarith
  have hlog : -Real.log (γ:ℝ) ≤ (L:ℝ) := rationalDNFLogPrecision_bound hγ
  have hxlog : Real.log x ≤ 1+5*(L:ℝ) := by
    unfold x
    rw [Real.log_div (by norm_num) (pow_ne_zero 5 hγ.ne'),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hdep0 : 0 ≤ dnfDependentPrefactor r γ := by
    unfold dnfDependentPrefactor
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
      (mul_nonneg (by positivity) (div_nonneg zero_le_two (dnfMoment_exponents r).2.2.le)))
      (dnfDenseMass_nonneg r hγ hγ₁)
  have hdep : dnfDependentPrefactor r γ ≤ (C:ℝ)*x^P := dependentEnvelope_bound r hr hγ hγ₁
  have hp : 1 ≤ x^P := one_le_pow₀ hx
  have hbd : 1+dnfDependentPrefactor r γ ≤ ((C:ℝ)+1)*x^P := by linarith
  have hpos : 0 < 1+dnfDependentPrefactor r γ := by linarith
  have hlog' : Real.log ((1+dnfDependentPrefactor r γ)/(γ:ℝ)^20) ≤
      (C:ℝ)+1+(P:ℝ)*(1+5*(L:ℝ))+20*(L:ℝ) := by
    rw [Real.log_div hpos.ne' (pow_ne_zero 20 hγ.ne'),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hb := Real.log_le_log hpos hbd
    rw [Real.log_mul (by positivity) (by positivity : x^P ≠ 0),Real.log_pow] at hb
    have hc := Real.log_le_sub_one_of_pos (by positivity : 0 < (C:ℝ)+1)
    have hm := mul_le_mul_of_nonneg_left hxlog (Nat.cast_nonneg (α := ℝ) P)
    linarith only [hb,hc,hm,hlog]
  have hR : 0 ≤ (C:ℝ)+1+(P:ℝ)*(1+5*(L:ℝ))+20*(L:ℝ) := by positivity
  unfold dnfShortWidth rationalDNFShortWidth
  apply Nat.add_le_add_left
  apply Nat.ceil_le.mpr
  push_cast
  have h := mul_le_mul (dnfMaskDecay_inverse_bound r) hlog'
    (Real.log_nonneg ((one_le_div₀ (pow_pos hγ 20)).mpr (by
      have h := pow_le_pow_left₀ hγ.le hγ₁ 20
      norm_num at h
      linarith))) (by positivity)
  simpa only [C,P,L,Nat.cast_add,Nat.cast_one] using h

def rationalDNFWidth (s r : ℕ) (γ : ℚ) : ℕ := r*rationalDNFWidthCutoff s γ

def rationalDNFDegree (s r k : ℕ) (γ : ℚ) : ℕ :=
  rationalDNFShortDegree r γ * rationalDNFShortWidth r γ +
    rationalDNFLongDegree r γ * rationalDNFWidth s r γ + k

end LeanPapers.LowRankCuts
