import LeanPapers.LowRankCuts.RationalDNFObservedGraph
import LeanPapers.LowRankCuts.PreparedDNFTrials

/-! Rational norm, center and cut-rank schedules for the prepared witness. -/

namespace LeanPapers.LowRankCuts

set_option maxHeartbeats 1400000

def rationalDNFBagDegree (s r k : ℕ) (γ : ℚ) : ℕ :=
  (⌈(1-rationalCommonDNFNoise s r k γ)⁻¹/rationalCommonDNFThreshold s r k γ⌉₊+1)^2

def rationalDNFCenterRate (s r k : ℕ) (γ : ℚ) : ℚ := 1/(8*((rationalDNFBagDegree s r k γ:ℚ)+1))

def rationalDNFMarkRadius (s r k : ℕ) (γ : ℚ) : ℚ := 4/rationalDNFCenterRate s r k γ

def rationalDNFWitnessNorm (r : ℕ) (γ R : ℚ) : ℚ :=
  let l := rationalDNFLongDegree r γ
  1+4*(((l:ℚ)+1)^2*R^l)*rationalDNFGraphMomentBound r γ

def rationalDNFExceptionCap (r : ℕ) (γ : ℚ) : ℕ :=
  r*rationalDNFShortWidth r γ * (rationalDNFDenseMass r γ * 2^rationalDNFShortWidth r γ)

def rationalDNFShortCap (r : ℕ) (γ : ℚ) : ℕ :=
  rationalDNFDenseMass r γ * 2^rationalDNFShortWidth r γ

def rationalDNFSweepErrorScale (r : ℕ) (γ R : ℚ) : ℚ :=
  let l := rationalDNFLongDegree r γ
  4*(((l:ℚ)+1)^2*R^l)*(3*((rationalDNFExceptionCap r γ:ℚ)+1)^l)

def naturalDNFLocalMoment (r : ℕ) : ℕ :=
  let m := 4*r
  let c := nativeTiltCount r
  (m+1)*2^m*(c+1)^m*c*(10+10^m)

def rationalDNFSweepCutoff (n r K : ℕ) (γ R hit : ℚ) : ℕ :=
  8*r*(naturalDNFLocalMoment r*(rationalDNFDenseMass r γ+K*r) +
    rationalDyadicLogCap (rationalDNFSweepErrorScale r γ R/(hit/(16*(n:ℚ)))))

def rationalDNFWitnessRank (s r : ℕ) (γ : ℚ) (T : ℕ) : ℕ :=
  2+2*(s+1)^2*(3*(rationalDNFShortCap r γ+1)^rationalDNFShortDegree r γ)*
    (3*(rationalDNFExceptionCap r γ*(1+2^r)+1)^rationalDNFLongDegree r γ)*
    (2^((dnfClusterWidthFactor r+1)*T)*3^(rationalDNFDenseMass r γ))

theorem preparedWitnessNorm_le_rational (r : ℕ) {γ R : ℚ}
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) (hR : 1 ≤ (R:ℝ)) :
    preparedWitnessNormBudget r γ R ≤ (rationalDNFWitnessNorm r γ R:ℝ) := by
  have hl := dnfLongDegree_le_rational r hγ
  have hm := dnfIndependentL4_le_rationalBound r hγ hγ₁
  unfold preparedWitnessNormBudget rationalDNFWitnessNorm
  push_cast
  have hln : (dnfLongDegree r γ:ℝ) ≤ rationalDNFLongDegree r γ := by exact_mod_cast hl
  have h₁ := pow_le_pow_left₀ (show 0 ≤ (dnfLongDegree r γ:ℝ)+1 by positivity)
    (add_le_add hln (show (1:ℝ) ≤ 1 from le_rfl)) 2
  have h₂ := pow_le_pow_right₀ hR hl
  have h := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hm
    (Real.exp_pos _).le (by positivity)
  simpa only [mul_assoc] using add_le_add (show (1:ℝ) ≤ 1 from le_rfl)
    (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num))

theorem preparedShortCount_le_rational (r : ℕ) {γ : ℚ} (hr : 0 < r)
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) :
    preparedShortCount r γ ≤ rationalDNFShortCap r γ := by
  unfold preparedShortCount rationalDNFShortCap
  apply Nat.ceil_le.mpr
  push_cast
  exact mul_le_mul (dnfDenseMass_le_rational r hγ)
    (pow_le_pow_right₀ (by norm_num) (dnfShortWidth_le_rational r hr hγ hγ₁)) (by positivity) (by positivity)

theorem preparedExceptionCount_le_rational (r : ℕ) {γ : ℚ} (hr : 0 < r)
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) :
    preparedExceptionCount r γ ≤ rationalDNFExceptionCap r γ :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (dnfShortWidth_le_rational r hr hγ hγ₁))
    (preparedShortCount_le_rational r hr hγ hγ₁)

private theorem exp_log_mul_add_one (x : ℝ) (hx : 0 < x) (d : ℕ) :
    Real.exp (Real.log x*d+1) ≤ 3*x^d := by
  rw [Real.exp_add,mul_comm (Real.log x) (d:ℝ),Real.exp_nat_mul,Real.exp_log hx,mul_comm]
  exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (pow_nonneg hx.le _)

private theorem dnfWitnessErrorScale_le_rational {r : ℕ} {γ R : ℚ}
    (hr : 0 < r) (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) (hR : 1 ≤ (R:ℝ)) :
    preparedWitnessErrorScale r γ R ≤ (rationalDNFSweepErrorScale r γ R:ℝ) := by
  have hl := dnfLongDegree_le_rational r hγ
  have he := preparedExceptionCount_le_rational r hr hγ hγ₁
  have hln : (dnfLongDegree r γ:ℝ) ≤ rationalDNFLongDegree r γ := by exact_mod_cast hl
  have hen : (preparedExceptionCount r γ:ℝ) ≤ rationalDNFExceptionCap r γ := by exact_mod_cast he
  unfold preparedWitnessErrorScale exceptionalCutNormBudget rationalDNFSweepErrorScale
  push_cast
  refine (mul_le_mul_of_nonneg_left (exp_log_mul_add_one _ (by positivity) _) (by positivity)).trans ?_
  have hbase : ((preparedExceptionCount r γ:ℝ)+1)^dnfLongDegree r γ ≤
      ((rationalDNFExceptionCap r γ:ℝ)+1)^rationalDNFLongDegree r γ :=
    (pow_le_pow_left₀ (by positivity) (add_le_add hen (show (1:ℝ) ≤ 1 from le_rfl)) _).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (rationalDNFExceptionCap r γ)]) hl)
  have hl' := pow_le_pow_right₀ hR hl
  have h₁ := pow_le_pow_left₀ (show 0 ≤ (dnfLongDegree r γ:ℝ)+1 by positivity)
    (add_le_add hln (show (1:ℝ) ≤ 1 from le_rfl)) 2
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul h₁ hl' (by positivity) (by positivity)) (by norm_num))
    (mul_le_mul_of_nonneg_left hbase (by norm_num)) (by positivity) (by positivity)

private theorem dnfLocalMoment_cast (r : ℕ) :
    (naturalDNFLocalMoment r:ℝ) = localCutMomentConstant (4*r) (nativeTiltCount r) 2 := by
  unfold naturalDNFLocalMoment localCutMomentConstant momentBudgetConstant
  push_cast
  norm_num

theorem preparedSweepCutoff_le_rational {n r K : ℕ} {γ R hit : ℚ}
    (hn : 0 < n) (hr : 0 < r) (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1)
    (hR : 1 ≤ (R:ℝ)) (hhit : 0 < (hit:ℝ)) :
    preparedSweepCutoff n r K γ R hit ≤ (rationalDNFSweepCutoff n r K γ R hit:ℝ) := by
  let m : ℝ := (naturalDNFLocalMoment r:ℕ)
  let q : ℚ := rationalDNFSweepErrorScale r γ R/(hit/(16*(n:ℚ)))
  let V : ℕ := rationalDyadicLogCap q
  let M : ℝ := (rationalDNFDenseMass r γ:ℝ)+(K:ℝ)*r
  let tol : ℝ := (hit:ℝ)/(16*(n:ℝ))
  have ht : 0 < tol := by unfold tol; positivity
  have hs : 0 < preparedWitnessErrorScale r γ R := by
    unfold preparedWitnessErrorScale exceptionalCutNormBudget
    have := zero_lt_one.trans_le hR
    positivity
  have hq : (q:ℝ) = (rationalDNFSweepErrorScale r γ R:ℝ)/tol := by unfold q tol; push_cast; rfl
  have hlog := (Real.log_le_log (div_pos hs ht)
    (div_le_div_of_nonneg_right (dnfWitnessErrorScale_le_rational hr hγ hγ₁ hR) ht.le))
  rw [← hq] at hlog
  have hlog' := hlog.trans (rationalDyadicLogCap_log q ((div_pos hs ht).trans_le
    (by rw [hq]; exact div_le_div_of_nonneg_right (dnfWitnessErrorScale_le_rational hr hγ hγ₁ hR) ht.le)))
  have hV : Real.log (preparedWitnessErrorScale r γ R/tol) ≤ (V:ℝ) :=
    hlog'.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))
  have hrp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm : 0 ≤ m := by positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hoff : preparedWitnessErrorOffset r K γ ≤ m*M := by
    unfold preparedWitnessErrorOffset
    rw [← dnfLocalMoment_cast]
    change m*(dnfDenseMass r γ+(K:ℝ)*r)/(4*(r:ℝ)) ≤ m*M
    apply (div_le_iff₀ (by positivity : 0 < 4*(r:ℝ))).mpr
    exact (mul_le_mul_of_nonneg_left (add_le_add (dnfDenseMass_le_rational r hγ) le_rfl) hm).trans
      (le_mul_of_one_le_right (mul_nonneg hm hM) (by linarith))
  have htilt : 0 < regularCutTilt r := by
    unfold regularCutTilt
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  unfold preparedSweepCutoff rationalDNFSweepCutoff
  apply (div_le_iff₀ htilt).mpr
  push_cast
  have hchange : (m*M+(V:ℝ)) = (naturalDNFLocalMoment r:ℝ) *
      ((rationalDNFDenseMass r γ:ℝ)+(K:ℝ)*r) + (rationalDyadicLogCap
        (rationalDNFSweepErrorScale r γ R/(hit/(16*(n:ℚ)))):ℝ) := rfl
  rw [← hchange]
  change _ ≤ (8*(r:ℝ)*(m*M+(V:ℝ)))*regularCutTilt r
  have hMul : 1 ≤ 8*(r:ℝ)*regularCutTilt r := by
    unfold regularCutTilt
    push_cast
    have hr' : (r:ℝ) ≠ 0 := by linarith
    rw [show 8*(r:ℝ)*(Real.log 2/(4*(r:ℝ))) = 2*Real.log 2 by field_simp [hr']; ring]
    linarith [Real.log_two_gt_d9]
  calc
    _ ≤ m*M+(V:ℝ) := add_le_add hoff hV
    _ ≤ (m*M+(V:ℝ))*(8*(r:ℝ)*regularCutTilt r) :=
      le_mul_of_one_le_right (by positivity) hMul
    _ = _ := by ring

attribute [local irreducible] preparedShortCount preparedExceptionCount dnfShortDegree dnfLongDegree
  rationalDNFShortCap rationalDNFExceptionCap rationalDNFShortDegree rationalDNFLongDegree dnfDenseMass
  rationalDNFDenseMass dnfClusterWidthFactor in
theorem preparedWitnessRank_le_rational (s : ℕ) {r T : ℕ} {γ : ℚ} {t : ℝ}
    (hr : 0 < r) (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) (hT : t ≤ T) :
    preparedWitnessRank s r γ t ≤ rationalDNFWitnessRank s r γ T := by
  have hshort : shortCutRankBudget (preparedShortCount r γ) (dnfShortDegree r γ) ≤
      3*(rationalDNFShortCap r γ+1)^rationalDNFShortDegree r γ := by
    unfold shortCutRankBudget
    apply Nat.ceil_le.mpr
    push_cast
    have hbase : (preparedShortCount r γ:ℝ)+1 ≤ (rationalDNFShortCap r γ:ℝ)+1 :=
      add_le_add (Nat.cast_le.mpr (preparedShortCount_le_rational r hr hγ hγ₁)) le_rfl
    refine (exp_log_mul_add_one _ (by positivity) _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (pow_le_pow_left₀ (by positivity) hbase _).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (rationalDNFShortCap r γ)])
        (dnfShortDegree_le_rational r hγ))
  have hex : exceptionalCutRankBudget (preparedExceptionCount r γ) r (dnfLongDegree r γ) ≤
      3*(rationalDNFExceptionCap r γ*(1+2^r)+1)^rationalDNFLongDegree r γ := by
    unfold exceptionalCutRankBudget
    apply Nat.ceil_le.mpr
    push_cast
    have hbase : (preparedExceptionCount r γ:ℝ)*(1+2^r)+1 ≤
        (rationalDNFExceptionCap r γ:ℝ)*(1+2^r)+1 :=
      add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (preparedExceptionCount_le_rational r hr hγ hγ₁))
        (by positivity)) le_rfl
    let x : ℝ := (preparedExceptionCount r γ:ℝ)*(1+2^r)+1
    let y : ℝ := (rationalDNFExceptionCap r γ:ℝ)*(1+2^r)+1
    let d := dnfLongDegree r γ
    let l := rationalDNFLongDegree r γ
    have hx : 0 < x := by unfold x; positivity
    have hy : 1 ≤ y := by unfold y; linarith [show 0 ≤ (rationalDNFExceptionCap r γ:ℝ)*(1+2^r) by positivity]
    change x ≤ y at hbase
    have hd : d ≤ l := dnfLongDegree_le_rational r hγ
    have h1 : x^d ≤ y^d := pow_le_pow_left₀ hx.le hbase d
    have h2 : y^d ≤ y^l := pow_le_pow_right₀ hy hd
    have hh : x^d ≤ y^l := h1.trans h2
    change Real.exp (Real.log x*(d:ℝ)+1) ≤ 3*y^l
    exact (exp_log_mul_add_one x hx d).trans (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 3 by norm_num))
  let L := (dnfClusterWidthFactor r+1)*T
  have htail : ⌈Real.exp (((dnfClusterWidthFactor r:ℝ)+1)*Real.log 2*t+dnfDenseMass r γ)⌉₊ ≤
      2^L*3^rationalDNFDenseMass r γ := by
    apply Nat.ceil_le.mpr
    push_cast
    calc
      _ ≤ Real.exp ((L:ℝ)*Real.log 2+(rationalDNFDenseMass r γ:ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hT (show 0 ≤ ((dnfClusterWidthFactor r:ℝ)+1)*Real.log 2 by
          exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
        have hm := dnfDenseMass_le_rational r hγ
        unfold L
        push_cast
        linarith only [h,hm]
      _ ≤ _ := by
        have he : Real.exp (rationalDNFDenseMass r γ:ℝ) = (Real.exp 1)^rationalDNFDenseMass r γ := by
          rw [← mul_one (rationalDNFDenseMass r γ:ℝ),Real.exp_nat_mul]
        rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),he]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _)
          (by positivity)
  unfold preparedWitnessRank rationalDNFWitnessRank
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hshort) hex) htail) _

end LeanPapers.LowRankCuts
