import LeanPapers.LowRankCuts.TribesLayers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Fourier layers of the unsigned complement of balanced disjoint Tribes. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
noncomputable section

/-- The indicator that no block is active. -/
def tribesUnsignedComplement {m w : ℕ} (x : Cube (Fin m × Fin w)) : ℝ :=
  (1 - tribesSigned x) / 2

def tribesUnsignedComplementLayerMass (m w ℓ : ℕ) : ℝ :=
  ∑ s ∈ tribesFourierLayer m w ℓ, walshCoeff tribesUnsignedComplement s ^ 2

private theorem tribes_unsigned_coeff {m w : ℕ} (s : Cube (Fin m × Fin w)) :
    walshCoeff tribesUnsignedComplement s =
      ((if s = (fun _ => false) then 1 else 0) - walshCoeff tribesSigned s) / 2 := by
  have hzero (x : Cube (Fin m × Fin w)) : walsh (fun _ => false) x = 1 := by
    simp [walsh, walshBit]
  have hconst : average (walsh s) = if s = (fun _ => false) then 1 else 0 := by
    simpa only [correlation, hzero, mul_one] using walsh_orthonormal s (fun _ => false)
  have hp (x : Cube (Fin m × Fin w)) : tribesUnsignedComplement x * walsh s x =
      (1/2) * (walsh s x - tribesSigned x * walsh s x) := by
    unfold tribesUnsignedComplement
    ring
  unfold walshCoeff correlation
  simp_rw [hp]
  rw [average_const_mul, average_sub, hconst]
  ring

private theorem tribes_zero_layer (m w : ℕ) :
    tribesFourierLayer m w 0 = {fun _ => false} := by
  ext s
  have he : tribesBlockLevel s = 0 ↔ s = (fun _ => false) := by
    simp only [tribesBlockLevel, Finset.card_eq_zero]
    constructor
    · intro h
      funext ij
      have hi : tribesRow s ij.1 = (fun _ => false) := by
        by_contra hne
        have hm : ij.1 ∈ tribesBlockSupport s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩
        rw [h] at hm
        exact Finset.notMem_empty _ hm
      exact congrFun hi ij.2
    · rintro rfl
      simp [tribesBlockSupport]
      intro i
      rfl
  simp [tribesFourierLayer, he]

theorem tribesUnsignedComplementLayerMass_binomial (m w ℓ : ℕ) :
    let p := tribesBlockProbability w
    tribesUnsignedComplementLayerMass m w ℓ =
      (1-p)^m*((m.choose ℓ : ℝ)*p^ℓ*(1-p)^(m-ℓ)) := by
  dsimp only
  by_cases hm : ℓ ≤ m
  · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · unfold tribesUnsignedComplementLayerMass
      rw [tribes_zero_layer, Finset.sum_singleton, tribes_unsigned_coeff, if_pos rfl,
        tribes_constant_coefficient]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      ring
    · have hc (s : Cube (Fin m × Fin w)) (hs : s ∈ tribesFourierLayer m w ℓ) :
          walshCoeff tribesUnsignedComplement s ^ 2 =
            (1/4) * walshCoeff tribesSigned s ^ 2 := by
        have hz : s ≠ (fun _ => false) := by
          rintro rfl
          have hlv := (Finset.mem_filter.mp hs).2
          have : tribesBlockLevel (m := m) (w := w) (fun _ => false) = 0 := by
            have hz : (fun _ => false) ∈ tribesFourierLayer m w 0 := by
              rw [tribes_zero_layer]
              exact Finset.mem_singleton_self _
            exact (Finset.mem_filter.mp hz).2
          rw [this] at hlv
          omega
        rw [tribes_unsigned_coeff, if_neg hz]
        ring
      calc
        _ = (1/4)*tribesFourierLayerMass m w ℓ := by
          simp only [tribesUnsignedComplementLayerMass, tribesFourierLayerMass, Finset.mul_sum]
          exact Finset.sum_congr rfl hc
        _ = _ := by rw [tribesFourierLayerMass_binomial m w ℓ hℓ hm]; ring
  · have he : tribesFourierLayer m w ℓ = ∅ := Finset.card_eq_zero.mp (by
        simp [tribesFourierLayer_card, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)])
    simp [tribesUnsignedComplementLayerMass, he, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]

private def balancedBinomial (m k : ℕ) : ℝ :=
  (m.choose k : ℝ) * ((m:ℝ)⁻¹)^k * (1-(m:ℝ)⁻¹)^(m-k)

private theorem reciprocal_one_sub_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < 1-(m:ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < m by omega)))

private theorem balancedBinomial_step {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    balancedBinomial m (k+1) ≤ balancedBinomial m k := by
  let p := (m:ℝ)⁻¹
  let q := 1-p
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := reciprocal_one_sub_pos hm
  by_cases hkm : k < m
  · have hchoose : (m.choose (k+1):ℝ)*((k+1:ℕ):ℝ) =
        (m.choose k:ℝ)*((m-k:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    have hqexp : q^(m-(k+1))*q = q^(m-k) := by
      rw [← pow_succ]
      congr 1
      omega
    have hstep : balancedBinomial m (k+1)*((k+1:ℕ):ℝ)*q =
        balancedBinomial m k*((m-k:ℕ):ℝ)*p := by
      change (m.choose (k+1):ℝ)*p^(k+1)*q^(m-(k+1))*((k+1:ℕ):ℝ)*q =
        (m.choose k:ℝ)*p^k*q^(m-k)*((m-k:ℕ):ℝ)*p
      calc
        _ = ((m.choose (k+1):ℝ)*((k+1:ℕ):ℝ))*p^k*(q^(m-(k+1))*q)*p := by
          rw [pow_succ p]
          ring
        _ = _ := by rw [hchoose,hqexp]; ring
    have hB (j : ℕ) : 0 ≤ balancedBinomial m j := by
      change 0 ≤ (m.choose j:ℝ)*p^j*q^(m-j)
      positivity
    have hpq : ((m-k:ℕ):ℝ)*p ≤ q := by
      have he : (m:ℝ)*p = 1 := mul_inv_cancel₀ (by exact_mod_cast (show m ≠ 0 by omega))
      rw [Nat.cast_sub hkm.le]
      have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
      unfold q
      nlinarith [mul_le_mul_of_nonneg_right hkr hp.le]
    apply (mul_le_mul_iff_of_pos_right hq).mp
    calc
      _ ≤ balancedBinomial m (k+1)*((k+1:ℕ):ℝ)*q := by
        apply mul_le_mul_of_nonneg_right _ hq.le
        calc
          _ = balancedBinomial m (k+1)*1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (show 1 ≤ k+1 by omega)) (hB _)
      _ = balancedBinomial m k*(((m-k:ℕ):ℝ)*p) := by rw [hstep,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpq (hB _)
  · unfold balancedBinomial
    rw [Nat.choose_eq_zero_of_lt (by omega : m < k+1), Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp.le _)) (pow_nonneg hq.le _)

private theorem balancedBinomial_one {m : ℕ} (hm : 2 ≤ m) :
    balancedBinomial m 1 = (1-(m:ℝ)⁻¹)^(m-1) := by
  unfold balancedBinomial
  rw [Nat.choose_one_right, pow_one, mul_inv_cancel₀, one_mul]
  exact_mod_cast (show m ≠ 0 by omega)

private theorem balancedBinomial_le_one {m k : ℕ} (hm : 2 ≤ m) :
    balancedBinomial m k ≤ (1-(m:ℝ)⁻¹)^(m-1) := by
  let q := 1-(m:ℝ)⁻¹
  have hq : 0 < q := reciprocal_one_sub_pos hm
  have hq1 : q ≤ 1 := by
    unfold q
    exact sub_le_self _ (by positivity)
  induction k with
  | zero =>
    have he : q^m = q^(m-1)*q := by rw [← pow_succ]; congr 1; omega
    change (m.choose 0:ℝ)*((m:ℝ)⁻¹)^0*q^(m-0) ≤ q^(m-1)
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    rw [he]
    exact mul_le_of_le_one_right (pow_nonneg hq.le _) hq1
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (balancedBinomial_one hm).le
    · exact (balancedBinomial_step hm hk).trans ih

private theorem balanced_powers {m : ℕ} (hm : 2 ≤ m) :
    (1-(m:ℝ)⁻¹)^m < 2/5 ∧ (1-(m:ℝ)⁻¹)^(m-1) ≤ 1/2 := by
  let p := (m:ℝ)⁻¹
  let q := 1-p
  have hq : 0 < q := reciprocal_one_sub_pos hm
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨?_,?_⟩
  · have hle : q ≤ Real.exp (-p) := by
      unfold q
      linarith only [Real.add_one_le_exp (-p)]
    have hpow := pow_le_pow_left₀ hq.le hle m
    rw [← Real.exp_nat_mul] at hpow
    have he : (m:ℝ)*(-p) = -1 := by
      unfold p
      rw [mul_neg, mul_inv_cancel₀ hmR]
    rw [he, Real.exp_neg] at hpow
    apply hpow.trans_lt
    have hE : (5:ℝ)/2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [← one_div]
    apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
    linarith only [hE]
  · let a := ((m-1:ℕ):ℝ)⁻¹
    have hd : 0 < ((m-1:ℕ):ℝ) := by exact_mod_cast (show 0 < m-1 by omega)
    have ha : 0 < a := inv_pos.mpr hd
    have hqinv : 1 + a = q⁻¹ := by
      unfold a q p
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have h₁ : (m:ℝ)-1 ≠ 0 := by
        have hM : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
        exact sub_ne_zero.mpr hM.ne'
      field_simp
      ring
    have hBern := one_add_mul_le_pow (a := a) (by linarith only [ha] : -2 ≤ a) (m-1)
    rw [hqinv, inv_pow] at hBern
    have he : ((m-1:ℕ):ℝ)*a = 1 := mul_inv_cancel₀ hd.ne'
    rw [he] at hBern
    have h2 : (2:ℝ) ≤ 1/q^(m-1) := by simpa only [one_div, one_add_one_eq_two] using hBern
    have hb := (le_div_iff₀ (pow_pos hq _)).mp h2
    change q^(m-1) ≤ (1:ℝ)/2
    linarith only [hb]

theorem tribesUnsignedComplementLayerMass_first {m w : ℕ} (hm : 2 ≤ m)
    (hp : tribesBlockProbability w = (m:ℝ)⁻¹) :
    tribesUnsignedComplementLayerMass m w 1 = (1-(m:ℝ)⁻¹)^(2*m-1) := by
  rw [tribesUnsignedComplementLayerMass_binomial, hp]
  let q := 1-(m:ℝ)⁻¹
  change q^m * balancedBinomial m 1 = q^(2*m-1)
  rw [balancedBinomial_one hm, ← pow_add]
  congr 1
  omega

theorem tribesUnsignedComplementLayerMass_le_first {m w : ℕ} (hm : 2 ≤ m)
    (hp : tribesBlockProbability w = (m:ℝ)⁻¹) (ℓ : ℕ) :
    tribesUnsignedComplementLayerMass m w ℓ ≤ tribesUnsignedComplementLayerMass m w 1 := by
  rw [tribesUnsignedComplementLayerMass_binomial m w ℓ,
    tribesUnsignedComplementLayerMass_binomial m w 1, hp]
  let q := 1-(m:ℝ)⁻¹
  change q^m * balancedBinomial m ℓ ≤ q^m * balancedBinomial m 1
  rw [balancedBinomial_one hm]
  exact mul_le_mul_of_nonneg_left (balancedBinomial_le_one hm)
    (pow_nonneg (reciprocal_one_sub_pos hm).le _)

/-- The exact threshold for a layer to carry more than twice the error. -/
theorem tribesUnsignedComplementLayerMass_threshold {m w : ℕ} (hm : 2 ≤ m)
    (hp : tribesBlockProbability w = (m:ℝ)⁻¹) (δ : ℝ) :
    (∃ ℓ, 2*δ < tribesUnsignedComplementLayerMass m w ℓ) ↔
      2*δ < (1-(m:ℝ)⁻¹)^(2*m-1) := by
  rw [← tribesUnsignedComplementLayerMass_first hm hp]
  exact ⟨fun ⟨ℓ,hℓ⟩ => hℓ.trans_le (tribesUnsignedComplementLayerMass_le_first hm hp ℓ),
    fun h => ⟨1,h⟩⟩

/-- At block success probability `1/m`, every Fourier block layer of the
unsigned complement has mass below `2 δ` at `δ = 1/10`. -/
theorem tribesUnsignedComplementLayerMass_lt_one_fifth {m w : ℕ} (hm : 2 ≤ m)
    (hp : tribesBlockProbability w = (m:ℝ)⁻¹) (ℓ : ℕ) :
    tribesUnsignedComplementLayerMass m w ℓ < 1/5 := by
  rw [tribesUnsignedComplementLayerMass_binomial, hp]
  let q := 1-(m:ℝ)⁻¹
  change q^m * balancedBinomial m ℓ < _
  obtain ⟨h0,h1⟩ := balanced_powers hm
  have hq : 0 < q := reciprocal_one_sub_pos hm
  calc
    _ ≤ q^m * q^(m-1) := mul_le_mul_of_nonneg_left (balancedBinomial_le_one hm) (by positivity)
    _ ≤ q^m * (1/2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < 1/5 := by linarith only [h0]

theorem dyadicTribesUnsignedComplementLayerMass_lt_one_fifth (w : ℕ) (hw : 0 < w) (ℓ : ℕ) :
    tribesUnsignedComplementLayerMass (2^w) w ℓ < 1/5 := by
  apply tribesUnsignedComplementLayerMass_lt_one_fifth
  · exact Nat.succ_le_of_lt (one_lt_pow₀ (by decide) hw.ne')
  · simp [tribesBlockProbability]

open Filter
open scoped Topology

theorem balancedUnsignedLayerThreshold_tendsto :
    Tendsto (fun m : ℕ => (1-(m:ℝ)⁻¹)^(2*m-1)) atTop (𝓝 (Real.exp (-2))) := by
  let q (m : ℕ) : ℝ := 1-(m:ℝ)⁻¹
  have hPow : Tendsto (fun m : ℕ => (q m)^m) atTop (𝓝 (Real.exp (-1))) := by
    simpa only [q,neg_div,one_div,sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-1)
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hq : Tendsto q atTop (𝓝 1) := by
    simpa only [q,sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInv
  have hExp : (Real.exp (-1))^2 / 1 = Real.exp (-2) := by
    rw [div_one,pow_two,← Real.exp_add]
    norm_num
  have h := (hPow.pow 2).div hq one_ne_zero
  rw [hExp] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  change ((q m)^m)^2 / q m = (q m)^(2*m-1)
  rw [div_eq_iff (reciprocal_one_sub_pos hm).ne',← pow_mul,Nat.mul_comm m 2,← pow_succ]
  congr 1
  omega

/-- The first layer attains the maximum on the balanced dyadic family,
and its mass converges to `exp (-2)`. -/
theorem dyadicTribesUnsignedComplementLayerMass_first_tendsto :
    Tendsto (fun w : ℕ => tribesUnsignedComplementLayerMass (2^w) w 1) atTop (𝓝 (Real.exp (-2))) := by
  have hPow : Tendsto (fun w : ℕ => (2:ℕ)^w) atTop atTop :=
    tendsto_atTop_mono (fun w => (Nat.lt_two_pow_self (n := w)).le) tendsto_id
  apply (balancedUnsignedLayerThreshold_tendsto.comp hPow).congr'
  filter_upwards [eventually_ge_atTop 1] with w hw
  exact (tribesUnsignedComplementLayerMass_first
    (Nat.succ_le_of_lt (one_lt_pow₀ (by decide) (by omega : w ≠ 0))) (by simp [tribesBlockProbability])).symm

end
end LeanPapers.LowRankCuts
