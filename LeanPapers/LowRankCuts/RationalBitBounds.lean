import LeanPapers.LowRankCuts.RationalParameterBounds
import LeanPapers.LowRankCuts.RationalPrefixSize
import Mathlib.Data.Rat.Lemmas

/-! Binary size bounds for the retained maps, prefix features, and boosted score. -/

namespace LeanPapers.LowRankCuts

def jacobiDepthBound (m K : ℕ) : ℕ := 6400 * m * K + 1

def jacobiRoundsBound (m K : ℕ) : ℕ := m ^ 2 * (40000 * K ^ 2 + 1)

def jacobiDenominatorBits (m K : ℕ) : ℕ :=
  (1 + 2 * (jacobiDepthBound m K + 1)) * jacobiRoundsBound m K

theorem jacobiDepth_polynomial (m K : ℕ) :
    dyadicCount (64 * (m : ℚ) / (1 / (100 * (K : ℚ)))) ≤ jacobiDepthBound m K := by
  have hc : 64 * (m : ℚ) / (1 / (100 * (K : ℚ))) = (6400 * m * K : ℕ) := by
    push_cast
    simp only [div_eq_mul_inv]
    ring_nf
    simp
  unfold dyadicCount jacobiDepthBound
  rw [hc, Nat.ceil_natCast]
  exact Nat.add_le_add_right (Nat.log_le_self _ _) 1

theorem jacobiRounds_polynomial (m K : ℕ) :
    m ^ 2 * dyadicCount (4 / (1 / (100 * (K : ℚ))) ^ 2) ≤ jacobiRoundsBound m K := by
  have hc : 4 / (1 / (100 * (K : ℚ))) ^ 2 = (40000 * K ^ 2 : ℕ) := by
    push_cast
    simp only [div_eq_mul_inv]
    ring_nf
    simp
  unfold dyadicCount jacobiRoundsBound
  rw [hc, Nat.ceil_natCast]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_le_self _ _) 1)

theorem retainedColumnDenBound_polynomial (m K : ℕ) :
    retainedColumnDenBound m K ≤ (2 : ℤ) ^ jacobiDenominatorBits m K := by
  unfold retainedColumnDenBound
  split
  · exact one_le_pow₀ (by decide)
  · change (2 * (2 : ℤ) ^ (2 * (dyadicCount (64 * (m : ℚ) / (1 / (100 * (K : ℚ)))) + 1))) ^
        (m ^ 2 * dyadicCount (4 / (1 / (100 * (K : ℚ))) ^ 2)) ≤ _
    rw [← pow_succ', ← pow_mul]
    apply pow_le_pow_right₀ (by decide)
    unfold jacobiDenominatorBits
    apply Nat.mul_le_mul _ (jacobiRounds_polynomial m K)
    rw [add_comm 1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (jacobiDepth_polynomial m K) _)) _

theorem jacobiDenominatorBits_mono {m m' K K' : ℕ} (hm : m ≤ m') (hK : K ≤ K') :
    jacobiDenominatorBits m K ≤ jacobiDenominatorBits m' K' := by
  unfold jacobiDenominatorBits jacobiDepthBound jacobiRoundsBound
  gcongr

theorem rationalPrefixDenBound_nonneg (K j : ℕ) : 0 ≤ rationalPrefixDenBound K j := by
  induction j with
  | zero => change (0 : ℤ) ≤ 1; decide
  | succ j ih =>
    change 0 ≤ rationalPrefixDenBound K j * retainedColumnDenBound (2 * retainedDimension K j) K
    obtain ⟨d, hd, h, _⟩ := rationalRetainedColumns_common_den
      (0 : Matrix (Fin (2 * retainedDimension K j)) (Fin (2 * retainedDimension K j)) ℚ) K
    exact mul_nonneg ih (hd.le.trans h)

theorem rationalPrefixDenBound_polynomial {K : ℕ} (hK : 0 < K) (j : ℕ) :
    rationalPrefixDenBound K j ≤ (2 : ℤ) ^ (j * jacobiDenominatorBits (2 * K) K) := by
  induction j with
  | zero => norm_num [rationalPrefixDenBound]
  | succ j ih =>
    change rationalPrefixDenBound K j * retainedColumnDenBound (2 * retainedDimension K j) K ≤ _
    have hp : 0 ≤ retainedColumnDenBound (2 * retainedDimension K j) K := by
      obtain ⟨d, hd, h, _⟩ := rationalRetainedColumns_common_den
        (0 : Matrix (Fin (2 * retainedDimension K j)) (Fin (2 * retainedDimension K j)) ℚ) K
      exact hd.le.trans h
    have hb := (retainedColumnDenBound_polynomial (2 * retainedDimension K j) K).trans
      (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2)
        (jacobiDenominatorBits_mono (Nat.mul_le_mul_left _ (retainedDimension_bound hK j)) le_rfl))
    rw [show (j + 1) * jacobiDenominatorBits (2 * K) K =
      j * jacobiDenominatorBits (2 * K) K + jacobiDenominatorBits (2 * K) K by ring, pow_add]
    exact mul_le_mul ih hb hp (by positivity)

theorem ClearsDenominator.den_le {x : ℚ} {d : ℤ} (hd : 0 < d) (h : ClearsDenominator d x) :
    (x.den : ℤ) ≤ d := by
  obtain ⟨a, ha⟩ := h
  have hq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx : x = Rat.divInt a d := by
    rw [Rat.divInt_eq_div]
    exact (eq_div_iff hq).mpr ha
  have hs : (x.den : ℤ) ∣ d := by rw [hx]; exact Rat.den_dvd _ _
  exact Int.le_of_dvd hd hs

/-- Exponents bound the canonical denominator and numerator, respectively.
Each integer fits in the indicated number of bits plus one magnitude bit. -/
def RationalEncodingBound (denExp numExp : ℕ) (x : ℚ) : Prop :=
  x.den ≤ 2 ^ denExp ∧ x.num.natAbs ≤ 2 ^ numExp

theorem rationalEncodingBound_of_common_den {x : ℚ} {D : ℤ} (hD : 0 < D)
    {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p) (hclear : ClearsDenominator D x)
    (habs : |x| ≤ (2 : ℚ) ^ b) : RationalEncodingBound p (p + b) x := by
  have hd : x.den ≤ (2 : ℕ) ^ p := by
    exact_mod_cast (hclear.den_le hD).trans hcap
  have hreal : (x.num.natAbs : ℚ) ≤ (2 : ℚ) ^ b * (x.den : ℚ) := by
    rw [← Rat.num_div_den x, abs_div, abs_of_nonneg (by positivity : 0 ≤ (x.den : ℚ)),
      div_le_iff₀ (by exact_mod_cast x.den_pos)] at habs
    simpa using habs
  have hd' : (x.den : ℚ) ≤ (2 : ℚ) ^ p := by exact_mod_cast hd
  have hnum := hreal.trans (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (2 : ℚ) ^ b))
  rw [← pow_add, add_comm b p] at hnum
  exact ⟨hd, by exact_mod_cast hnum⟩

def rationalInputDenBits (ε : ℚ) : ℕ := Nat.log 2 ε.den + 1

private theorem int_mul_pow_caps {x y : ℤ} {a b : ℕ} (hy : 0 ≤ y)
    (hx : x ≤ (2 : ℤ) ^ a) (hyt : y ≤ (2 : ℤ) ^ b) : x * y ≤ (2 : ℤ) ^ (a + b) := by
  rw [pow_add]
  exact mul_le_mul hx hyt hy (by positivity)

private theorem int_sq_pow_cap {x : ℤ} {a : ℕ} (hx₀ : 0 ≤ x) (hx : x ≤ (2 : ℤ) ^ a) :
    x ^ 2 ≤ (2 : ℤ) ^ (2 * a) := by
  rw [Nat.mul_comm 2 a, pow_mul]
  exact pow_le_pow_left₀ hx₀ hx 2

theorem rationalAgnosticBoostStep_den_bound (ε : ℚ) :
    ((rationalAgnosticBoostStep ε).den : ℤ) ≤ (2 : ℤ) ^ (2 * rationalInputDenBits ε + 17) := by
  have hd : (0 : ℤ) < (ε.den : ℤ) := by exact_mod_cast ε.den_pos
  have hε : ClearsDenominator (ε.den : ℤ) ε := ClearsDenominator.of_div (num := ε.num) hd.ne'
    (by simpa using (Rat.num_div_den ε).symm)
  have hstep : rationalAgnosticBoostStep ε = ε * ε / (131072 : ℤ) := by
    unfold rationalAgnosticBoostStep
    norm_num
    ring
  have hc : ClearsDenominator ((ε.den : ℤ) * ε.den * 131072) (rationalAgnosticBoostStep ε) := by
    rw [hstep]
    exact (hε.mul hε).div_int _
  have hh : (ε.den : ℤ) ≤ (2 : ℤ) ^ rationalInputDenBits ε := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ε.den).le
  apply (hc.den_le (by positivity)).trans
  have hh' := int_sq_pow_cap hd.le hh
  have hz : (131072 : ℤ) ≤ (2 : ℤ) ^ 17 := by decide
  simpa only [pow_two] using int_mul_pow_caps (by decide : (0 : ℤ) ≤ 131072) hh' hz

def boostedScoreBitsPoly (n R L inputDenBits : ℕ) : ℕ :=
  let K := widthBound (n + 1) R L
  boostRoundsBound L *
    (2 * inputDenBits + 17 + 2 + 2 * n * jacobiDenominatorBits (2 * K) K +
      terminalSamplesBound (2 * K) L)

theorem rationalScoreEncoding_polynomial (n R : ℕ) {ε : ℚ} (hε : 0 < ε)
    (order : Equiv.Perm (Fin (n + 1))) (f : Cube (Fin (n + 1)) → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (draws : RationalTrainingTape n R ε) :
    let cfg := rationalTrainingParameters ε
    let rounds := rationalTrainingRounds ε
    let p := boostedScoreBitsPoly n R (inverseAccuracy ε) (rationalInputDenBits ε)
    ∀ x, RationalEncodingBound p p (evaluateRationalScore cfg.step
      (runAdaptive (rationalBoostStep cfg (rationalSpectralWeak n R ε order) f)
        rounds ⟨[], false⟩ draws).program x) := by
  let cfg := rationalTrainingParameters ε
  let rounds := rationalTrainingRounds ε
  let L := inverseAccuracy ε
  let K := rationalSweepWidth (n + 1) R ε
  let K' := widthBound (n + 1) R L
  let d := rationalSweepTerminalDim n R ε
  let e := rationalInputDenBits ε
  let W := boostedScoreBitsPoly n R L e
  have hK : 0 < K := by dsimp [K, rationalSweepWidth]; omega
  have hKK' : K ≤ K' := rationalSweepWidth_polynomial _ _ hε L (inverseAccuracy_le ε)
  let p := n * jacobiDenominatorBits (2 * K') K'
  have hD : rationalPrefixDenBound K n ≤ (2 : ℤ) ^ p := (rationalPrefixDenBound_polynomial hK n).trans
    (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _
      (jacobiDenominatorBits_mono (Nat.mul_le_mul_left 2 hKK') hKK')))
  let T := terminalSamplesBound (2 * K') L
  have ht : rationalBlockSamples (rationalTerminalTolerance d ε) ≤ T :=
    (rationalTerminalSamples_polynomial d hε L (inverseAccuracy_le ε)).trans (by
      have hd := (rationalSweepTerminalDim_le n R ε).trans (Nat.mul_le_mul_left 2 hKK')
      unfold T terminalSamplesBound
      gcongr)
  have hT : (rationalBlockSamples (rationalTerminalTolerance d ε) : ℤ) ≤ (2 : ℤ) ^ T := by
    exact_mod_cast ht.trans (Nat.lt_two_pow_self).le
  let t := rationalBlockSamples (rationalTerminalTolerance d ε)
  have hDp : 0 ≤ rationalPrefixDenBound K n := rationalPrefixDenBound_nonneg K n
  let cap := 2 * e + 17 + 2 + 2 * p + T
  have hstep : (cfg.step.den : ℤ) ≤ (2 : ℤ) ^ (2 * e + 17) := rationalAgnosticBoostStep_den_bound ε
  let Z := rationalPrefixDenBound K n
  have ht₀ : 0 ≤ (t : ℤ) := Int.natCast_nonneg _
  have hprod : (cfg.step.den : ℤ) * rationalWeakDenFactorBound n R ε ≤ (2 : ℤ) ^ cap := by
    change (cfg.step.den : ℤ) * (4 * Z ^ 2 * (t : ℤ)) ≤ _
    have hh : Z ^ 2 ≤ (2 : ℤ) ^ (2 * p) := int_sq_pow_cap hDp hD
    have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ 2 := by decide
    rw [← mul_assoc, ← mul_assoc]
    exact int_mul_pow_caps ht₀ (int_mul_pow_caps (sq_nonneg Z)
      (int_mul_pow_caps (by decide : (0 : ℤ) ≤ 4) hstep h4) hh) hT
  have hnprod : 0 ≤ (cfg.step.den : ℤ) * rationalWeakDenFactorBound n R ε := by
    change 0 ≤ (cfg.step.den : ℤ) * (4 * Z ^ 2 * (t : ℤ))
    exact mul_nonneg (Int.natCast_nonneg _) (mul_nonneg (mul_nonneg (by decide) (sq_nonneg _)) ht₀)
  obtain ⟨D, hd, hDcap, hall⟩ := rationalSpectralScore_common_den n R ε order cfg f hf rounds draws
  have hW : D ≤ (2 : ℤ) ^ W := by
    refine hDcap.trans ((pow_le_pow_left₀ hnprod hprod rounds).trans ?_)
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by decide)
    have hrounds : rounds ≤ boostRoundsBound L := rationalTrainingRounds_polynomial hε L (inverseAccuracy_le ε)
    have hw : W = boostRoundsBound L * cap := by
      unfold W boostedScoreBitsPoly cap p T K'
      ring
    rw [hw, Nat.mul_comm cap rounds]
    exact Nat.mul_le_mul_right _ hrounds
  dsimp only
  intro x
  let program := (runAdaptive (rationalBoostStep cfg (rationalSpectralWeak n R ε order) f)
    rounds ⟨[], false⟩ draws).program
  have hscore : |evaluateRationalScore cfg.step program x| ≤ (2 : ℚ) ^ 0 := by
    have hb := evaluateScore_bounded (cfg.step : ℝ) (program.map RationalScoreMove.toReal) x
    rw [← evaluateRationalScore_cast, realCast_apply] at hb
    simpa only [pow_zero] using (show |evaluateRationalScore cfg.step program x| ≤ (1 : ℚ) by exact_mod_cast hb)
  simpa only [add_zero] using rationalEncodingBound_of_common_den hd hW (hall x) hscore

end LeanPapers.LowRankCuts
