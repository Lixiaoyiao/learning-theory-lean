import LeanPapers.LowRankCuts.TribesAmbiguityLower
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Eliminate the width threshold in the fixed-error ambiguity lower bound. -/

namespace LeanPapers.LowRankCuts

noncomputable section

/-- An advantage η over the best constant on Tribes requires linearly
many terms and a logarithmic size at least ηm/(8t) up to explicit constants. -/
theorem tribes_ambiguity_log_size_lower {m w S t : ℕ} {η : ℝ}
    (hm : 0 < m) (hw : 0 < w) (ht : 0 < t) (hη : 0 < η) (hSize : 0 < η*(m:ℝ)/4-1)
    (hMean : (m:ℝ)*tribesBlockProbability w ≤ 1)
    (conj : Fin S → Conjunction (Fin m × Fin w))
    (hAmb : ∀ z, ambiguityCount conj z ≤ t)
    (hErr : signedError tribesSigned (dnfSign Finset.univ (fun i => (conj i).holds)) ≤
      tribesBestConstantError m w-η) :
    η*(m:ℝ)/4-1 ≤ (S:ℝ) ∧
    (η*(m:ℝ)/4-1)/(2*(t:ℝ))-(3/2+Real.log (2/η)/Real.log 2) ≤ Real.log (S:ℝ)/Real.log 2 := by
  have hErr₀ : 0 ≤ signedError tribesSigned (dnfSign Finset.univ (fun i => (conj i).holds)) := by
    rw [signedError_eq_disagreement]
    · exact average_nonneg (fun _ => by split <;> norm_num)
    · intro x
      unfold tribesSigned
      split <;> simp
    · intro x
      unfold dnfSign
      split <;> simp
  have hβ : tribesBestConstantError m w ≤ 1/2 := by
    rw [tribesBestConstantError_eq]
    rcases le_total ((1-tribesBlockProbability w)^m) (1/2) with hp | hp
    · exact (min_le_left _ _).trans hp
    · exact (min_le_right _ _).trans (by linarith)
  have hη₁ : η ≤ 1 := by linarith
  let Q := (2/η)*((S:ℝ)+1)
  let L := Real.log Q/Real.log 2
  let W := ⌈L⌉₊
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ : 1 ≤ Q := by
    have h2 : 1 ≤ 2/η := (le_div_iff₀ hη).2 (by linarith)
    exact one_le_mul_of_one_le_of_one_le h2 (by linarith [Nat.cast_nonneg (α := ℝ) S])
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg hQ) hlog.le
  have hPow : Q ≤ (2:ℝ)^W := by
    have hWL : L ≤ (W:ℝ) := Nat.le_ceil L
    have h := Real.exp_le_exp.mpr ((div_le_iff₀ hlog).mp hWL)
    rwa [Real.exp_log (zero_lt_one.trans_le hQ), Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
  have hTrim : (S:ℝ)*((2:ℝ)^W)⁻¹ ≤ η/2 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    have hProd := mul_le_mul_of_nonneg_left hPow (show 0 ≤ η/2 by positivity)
    have hId : η/2*Q = (S:ℝ)+1 := by dsimp [Q]; field_simp
    rw [hId] at hProd
    linarith
  obtain ⟨hS,hW⟩ := tribes_ambiguity_term_width_lower hm hw ht hSize hMean conj hAmb hErr hTrim
  have hs : (0:ℝ) < S := hSize.trans_le hS
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hW₀ : 1 ≤ 2*W := by
    by_contra! hn
    have hzero : 2*W-1=0 := by omega
    rw [hzero,Nat.mul_zero,Nat.cast_zero] at hW
    linarith
  rw [Nat.cast_mul,Nat.cast_sub hW₀,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hW
  have hWupper : (W:ℝ) ≤ L+1 := (Nat.ceil_lt_add_one hL).le
  have hLowerL : (η*(m:ℝ)/4-1)/(2*(t:ℝ)) - 1/2 ≤ L := by
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hWupper htR.le]
  have hLogS : Real.log ((S:ℝ)+1) ≤ Real.log 2+Real.log (S:ℝ) := by
    have hs₁ : (1:ℝ) ≤ S := by exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hs : 0 < S))
    have h := Real.log_le_log (by positivity : 0 < (S:ℝ)+1) (show (S:ℝ)+1 ≤ 2*(S:ℝ) by linarith)
    rwa [Real.log_mul (by norm_num) hs.ne'] at h
  have hLupper : L ≤ Real.log (2/η)/Real.log 2 + 1 + Real.log (S:ℝ)/Real.log 2 := by
    unfold L Q
    rw [Real.log_mul (by positivity : (2/η:ℝ) ≠ 0) (by positivity : (S:ℝ)+1 ≠ 0),add_div]
    have h := div_le_div_of_nonneg_right hLogS hlog.le
    rw [add_div,div_self hlog.ne'] at h
    linarith
  exact ⟨hS,by linarith⟩

/-- For fixed η, the displayed linear and exponential lower bounds hold
uniformly over all positive ambiguity budgets once ηm ≥ 8. -/
theorem tribes_ambiguity_fixed_gap_lower {m w S t : ℕ} {η : ℝ}
    (hm : 0 < m) (hw : 0 < w) (ht : 0 < t) (hη : 0 < η) (hSize : 8 ≤ η*(m:ℝ))
    (hMean : (m:ℝ)*tribesBlockProbability w ≤ 1)
    (conj : Fin S → Conjunction (Fin m × Fin w))
    (hAmb : ∀ z, ambiguityCount conj z ≤ t)
    (hErr : signedError tribesSigned (dnfSign Finset.univ (fun i => (conj i).holds)) ≤
      tribesBestConstantError m w-η) :
    η*(m:ℝ)/16 ≤ (S:ℝ) ∧
    η*(m:ℝ)/(16*(t:ℝ))-(3/2+Real.log (2/η)/Real.log 2) ≤ Real.log (S:ℝ)/Real.log 2 := by
  have hPositive : 0 < η*(m:ℝ)/4-1 := by linarith
  obtain ⟨hS,hL⟩ := tribes_ambiguity_log_size_lower hm hw ht hη hPositive hMean conj hAmb hErr
  have hMiddle : η*(m:ℝ)/(16*(t:ℝ)) ≤ (η*(m:ℝ)/4-1)/(2*(t:ℝ)) := calc
    _ = (η*(m:ℝ)/8)/(2*(t:ℝ)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨by linarith,by linarith⟩

end
end LeanPapers.LowRankCuts
