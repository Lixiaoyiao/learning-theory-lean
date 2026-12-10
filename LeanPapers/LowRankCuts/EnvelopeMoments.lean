import LeanPapers.LowRankCuts.DependentMoments

/-! A local moment budget for positive conjunction envelopes at a cut. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

def dyadicMass (width : ℕ) : ℝ := ((2 : ℝ)^width)⁻¹

theorem dyadicMass_pos (w : ℕ) : 0 < dyadicMass w := by unfold dyadicMass; positivity

theorem dyadicMass_le_one (w : ℕ) : dyadicMass w ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

theorem dyadicMass_antitone : Antitone dyadicMass := by
  intro i j hij
  simpa only [dyadicMass, one_div] using one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^i)
    (pow_le_pow_right₀ (by norm_num) hij)

theorem dyadicMass_add (a b : ℕ) : dyadicMass (a+b) = dyadicMass a * dyadicMass b := by
  simp [dyadicMass, pow_add, mul_inv_rev, mul_comm]

private theorem one_add_pow_budget {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    (1+z)^m ≤ 1 + ((m:ℝ)+1)*2^m*(z+z^m) := by
  have hc : 0 ≤ ((m:ℝ)+1)*2^m := by positivity
  by_cases hz₁ : z ≤ 1
  · have hs : (∑ i ∈ Finset.range m, (z+1)^i) ≤ (m:ℝ)*2^m := by
      calc
        _ ≤ ∑ _i ∈ Finset.range m, (2:ℝ)^m := by
          apply Finset.sum_le_sum
          intro i hi
          exact (pow_le_pow_left₀ (by positivity : 0 ≤ z+1) (by linarith : z+1 ≤ 2) i).trans
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
        _ = _ := by simp [nsmul_eq_mul]
    have he := geom_sum_mul_add z m
    rw [add_comm (1:ℝ) z, ← he]
    have h := mul_le_mul_of_nonneg_right hs hz
    have hpow := mul_nonneg hc (pow_nonneg hz m)
    nlinarith [mul_nonneg hz (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m)]
  · have hz' : 1 ≤ z := le_of_lt (lt_of_not_ge hz₁)
    have h : (1+z)^m ≤ 2^m*z^m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity : 0 ≤ 1+z) (by linarith : 1+z ≤ 2*z) m
    have hm : (2:ℝ)^m*z^m ≤ ((m:ℝ)+1)*2^m*z^m := by
      have h0 : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hb := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ (2:ℝ)^m*z^m)
      simpa only [one_mul, mul_assoc] using hb
    linarith [mul_nonneg hc hz]

private theorem sum_pow_budget {K : Type*} [Fintype K] {m : ℕ} (hm : 1 ≤ m)
    (f : K → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i)^m ≤ ((Fintype.card K : ℝ)+1)^m * ∑ i, f i ^ m := by
  have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := f)
    (p := (m:ℝ)) (by exact_mod_cast hm) (fun i _ => hf i)
  have hE : (m:ℝ) - 1 = ((m-1:ℕ):ℝ) := by rw [Nat.cast_sub hm]; norm_num
  rw [hE] at hh
  simp only [Real.rpow_natCast, Finset.card_univ] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun i _ => pow_nonneg (hf i) _)))
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (Fintype.card K:ℝ) ≤ (Fintype.card K:ℝ)+1) _).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card K)]) (Nat.sub_le _ _))

def momentBudgetConstant (m count : ℕ) : ℝ :=
  ((m:ℝ)+1)*2^m*((count:ℝ)+1)^m

theorem momentBudgetConstant_nonneg (m count : ℕ) : 0 ≤ momentBudgetConstant m count := by
  unfold momentBudgetConstant
  positivity

/-- A positive conjunction sum has a local moment bound in terms of
the first and `m`th powers of its amplitudes times the conjunction masses. -/
theorem conjunctionEnvelope_moment {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    {m : ℕ} (hm : 1 ≤ m) (B : K → Finset I) (a : K → ℝ) (ha : ∀ k, 0 ≤ a k) :
    average (fun x : Cube I => (1+∑ k, a k*allTrue (B k) x)^m) ≤
      1 + momentBudgetConstant m (Fintype.card K) * ∑ k, (a k + a k^m) * dyadicMass (B k).card := by
  let z (k : K) (x : Cube I) := a k * allTrue (B k) x
  let N := ((Fintype.card K:ℝ)+1)^m
  let C := ((m:ℝ)+1)*2^m
  have hz (k x) : 0 ≤ z k x := mul_nonneg (ha k) (allTrue_nonneg _ _)
  have hN : 1 ≤ N := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card K)])
  have hpoint (x : Cube I) : (1+∑ k, z k x)^m ≤ 1+C*N*∑ k, (z k x + z k x^m) := by
    have h₁ : (∑ k, z k x) ≤ N * ∑ k, z k x :=
      le_mul_of_one_le_left (Finset.sum_nonneg (fun k _ => hz k x)) hN
    have h₂ := sum_pow_budget hm (fun k => z k x) (fun k => hz k x)
    have h := one_add_pow_budget (show 0 ≤ ∑ k, z k x from Finset.sum_nonneg (fun k _ => hz k x)) m
    refine h.trans ?_
    rw [Finset.sum_add_distrib]
    have he := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by unfold C; positivity : 0 ≤ C)
    nlinarith only [he]
  refine (average_mono hpoint).trans_eq ?_
  simp only [average_add, average_const, average_const_mul, average_finset_sum, momentBudgetConstant, C, N]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have he (x : Cube I) : z k x + z k x^m = (a k + a k^m) * allTrue (B k) x := by
    unfold z allTrue indicator
    split
    · simp
    · simp [Nat.ne_of_gt hm]
  rw [← average_add]
  simp only [he, average_const_mul, allTrue_mass, dyadicMass]

theorem widthMomentTilt_pow (w m : ℕ) (hm : 0 < m) :
    Real.exp (Real.log 2 / (m:ℝ) * w)^m = (2:ℝ)^w := by
  rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul,
    Real.log_exp]
  congr 1
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem dyadicMass_mul_pow (w : ℕ) : dyadicMass w * (2:ℝ)^w = 1 :=
  inv_mul_cancel₀ (by positivity)

/-- A term with a projected width and a residual width contributes as a
single full-width term, up to the factor lost to the tilt. -/
theorem tilted_envelope_charge_le {a C θ : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hθ : 1 ≤ θ) {m : ℕ} (hm : 1 ≤ m) (w extra active : ℕ)
    (ht : θ^m ≤ (2:ℝ)^w) (hc : a ≤ C*θ*dyadicMass extra) :
    (a+a^m)*dyadicMass active ≤ (C+C^m)*(2:ℝ)^w*dyadicMass (extra+active) := by
  let σ := dyadicMass extra
  have hσ : 0 ≤ σ := (dyadicMass_pos _).le
  have hθ₀ : 0 ≤ θ := zero_le_one.trans hθ
  have hb : θ ≤ (2:ℝ)^w := by
    have hh := pow_le_pow_right₀ hθ hm
    simpa only [pow_one] using hh.trans ht
  have hlin : a ≤ C*(2:ℝ)^w*σ := hc.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) hσ)
  have hpow : a^m ≤ C^m*(2:ℝ)^w*σ := by
    refine (pow_le_pow_left₀ ha hc m).trans ?_
    rw [mul_pow, mul_pow]
    apply mul_le_mul (mul_le_mul_of_nonneg_left ht (pow_nonneg hC _))
    · have hh := pow_le_pow_of_le_one hσ (dyadicMass_le_one extra) hm
      simpa only [pow_one] using hh
    · positivity
    · positivity
  rw [dyadicMass_add]
  have hs := mul_le_mul_of_nonneg_right (add_le_add hlin hpow) (dyadicMass_pos active).le
  exact hs.trans_eq (by unfold σ; ring)

end
end LeanPapers.LowRankCuts
