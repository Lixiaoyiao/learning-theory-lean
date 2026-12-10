import LeanPapers.LowRankCuts.TribesLayers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! Finite mass and support bounds at the dyadic balance used in Appendix D.1. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
noncomputable section

private theorem le_of_two_sq_le {m k : ℕ} (hk : 2*k^2 ≤ m) : k ≤ m := by
  by_cases hk0 : k = 0
  · simp [hk0]
  have h : k*1 ≤ k*k := Nat.mul_le_mul_left k (by omega)
  nlinarith only [h, hk]

private theorem normalizedDescFactorial_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 2*k^2 ≤ m) :
    let D := (m.descFactorial k:ℝ)*((m:ℝ)⁻¹)^k
    1/2 ≤ D ∧ D ≤ 1 := by
  let t := (m:ℝ)⁻¹
  let D := (m.descFactorial k:ℝ)*t^k
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 < t := inv_pos.mpr hmR
  have he : (m:ℝ)*t = 1 := mul_inv_cancel₀ hmR.ne'
  have hkm : k ≤ m := le_of_two_sq_le hk
  change 1/2 ≤ D ∧ D ≤ 1
  constructor
  · have hbelow : (m-k)^k ≤ m.descFactorial k :=
      (Nat.pow_le_pow_left (by omega : m-k ≤ m+1-k) k).trans (Nat.pow_sub_le_descFactorial m k)
    have hB : ((m:ℝ)-(k:ℝ))^k ≤ (m.descFactorial k:ℝ) := by
      rw [← Nat.cast_sub hkm, ← Nat.cast_pow]
      exact_mod_cast hbelow
    have hkt : (k:ℝ)*t ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) ht.le).trans_eq he
    have hsqR : 2*(k:ℝ)^2 ≤ (m:ℝ) := by exact_mod_cast hk
    have hsq : 2*(k:ℝ)^2*t ≤ 1 :=
      (mul_le_mul_of_nonneg_right hsqR ht.le).trans_eq he
    have hBern := one_add_mul_le_pow (a := -((k:ℝ)*t)) (by linarith only [hkt]) k
    calc
      _ ≤ 1+(k:ℝ)*(-((k:ℝ)*t)) := by nlinarith only [hsq]
      _ ≤ (1+-((k:ℝ)*t))^k := hBern
      _ = ((m:ℝ)-(k:ℝ))^k*t^k := by rw [← mul_pow, sub_mul, he]; ring
      _ ≤ D := mul_le_mul_of_nonneg_right hB (pow_nonneg ht.le _)
  · have hb : (m.descFactorial k:ℝ) ≤ (m:ℝ)^k := by
      exact_mod_cast Nat.descFactorial_le_pow m k
    calc
      D ≤ (m:ℝ)^k*t^k := mul_le_mul_of_nonneg_right hb (pow_nonneg ht.le _)
      _ = 1 := by rw [← mul_pow, he, one_pow]

private theorem balancedNoBlockPower_bounds {m k : ℕ} (hm : 2 ≤ m) :
    let q := 1-(m:ℝ)⁻¹
    Real.exp (-4) ≤ q^(2*m-k) ∧ q^(2*m-k) ≤ 1 := by
  let t := (m:ℝ)⁻¹
  let q := 1-t
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < t := by unfold t; positivity
  have htHalf : t ≤ 1/2 := by
    unfold t
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hmR
  have hq : 0 < q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 := sub_le_self _ ht.le
  have hqinv : q⁻¹ ≤ 1+2*t := by
    rw [← one_div]
    apply (div_le_iff₀ hq).mpr
    dsimp only [q]
    nlinarith only [mul_nonneg ht.le (show 0 ≤ 1-2*t by linarith)]
  have hl : -2*t ≤ Real.log q := by
    linarith only [Real.one_sub_inv_le_log_of_pos hq, hqinv]
  have hprod : (m:ℝ)*t = 1 := mul_inv_cancel₀ (by positivity)
  have hexp : (((2*m-k:ℕ):ℝ)) ≤ 2*(m:ℝ) := by exact_mod_cast (Nat.sub_le (2*m) k)
  change Real.exp (-4) ≤ q^(2*m-k) ∧ q^(2*m-k) ≤ 1
  refine ⟨?_, pow_le_one₀ hq.le hq1⟩
  apply (Real.le_log_iff_exp_le (pow_pos hq _)).mp
  rw [Real.log_pow]
  calc
    _ = (2*(m:ℝ))*(-2*t) := by linear_combination 4*hprod
    _ ≤ ((2*m-k:ℕ):ℝ)*(-2*t) := mul_le_mul_of_nonpos_right hexp (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem dyadicTribesLayerMass_factorial_eq (w k : ℕ) (hk : 0 < k) (hkm : k ≤ 2^w) :
    let m : ℕ := 2^w
    tribesFourierLayerMass m w k*(k.factorial:ℝ) =
      4*((m.descFactorial k:ℝ)*((m:ℝ)⁻¹)^k)*(1-(m:ℝ)⁻¹)^(2*m-k) := by
  let m : ℕ := 2^w
  have hp : tribesBlockProbability w = (m:ℝ)⁻¹ := by simp [m, tribesBlockProbability]
  have hc : (m.descFactorial k:ℝ) = (k.factorial:ℝ)*(m.choose k:ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
  have hexp : m+(m-k) = 2*m-k := by omega
  change tribesFourierLayerMass m w k*(k.factorial:ℝ) = _
  rw [tribesFourierLayerMass_binomial _ _ _ hk hkm, hp, hc, ← hexp, pow_add]
  ring

/-- At dyadic balance the mass of a growing low block layer is bounded above
and below by explicit constant multiples of the inverse factorial. -/
theorem dyadicTribesLayerMass_factorial_bounds (w k : ℕ) (hw : 0 < w) (hk : 0 < k)
    (hks : 2*k^2 ≤ (2:ℕ)^w) :
    let m : ℕ := 2^w
    2*Real.exp (-4) ≤ tribesFourierLayerMass m w k*(k.factorial:ℝ) ∧
      tribesFourierLayerMass m w k*(k.factorial:ℝ) ≤ 4 := by
  let m : ℕ := 2^w
  have hm : 2 ≤ m := Nat.succ_le_of_lt (one_lt_pow₀ (by decide) hw.ne')
  obtain ⟨hD₀,hD₁⟩ := normalizedDescFactorial_bounds hm hks
  obtain ⟨hQ₀,hQ₁⟩ := balancedNoBlockPower_bounds (k := k) hm
  change 2*Real.exp (-4) ≤ tribesFourierLayerMass m w k*(k.factorial:ℝ) ∧
    tribesFourierLayerMass m w k*(k.factorial:ℝ) ≤ 4
  rw [dyadicTribesLayerMass_factorial_eq w k hk (le_of_two_sq_le hks)]
  constructor
  · calc
      _ = 4*((1:ℝ)/2)*Real.exp (-4) := by ring
      _ ≤ _ := by
        gcongr
  · calc
      _ ≤ (4:ℝ)*1*1 := by
        gcongr
        exact (Real.exp_pos _).le.trans hQ₀
      _ = _ := by ring

theorem dyadicTribesLayer_card_bounds (w k : ℕ) (hk : k ≤ (2:ℕ)^w) :
    let m : ℕ := 2^w
    (m-1)^k ≤ (tribesFourierLayer m w k).card ∧
      (tribesFourierLayer m w k).card ≤ m^(2*k) := by
  let m : ℕ := 2^w
  change (m-1)^k ≤ (tribesFourierLayer m w k).card ∧ _
  rw [tribesFourierLayer_card]
  change (m-1)^k ≤ m.choose k*(m-1)^k ∧ m.choose k*(m-1)^k ≤ m^(2*k)
  constructor
  · calc
      _ = 1*(m-1)^k := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_pos hk)
  · rw [Nat.mul_comm 2 k, pow_mul, pow_two]
    exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

/-- An explicit safe accuracy threshold for the inverse-factorial layer
obstruction in the dyadic family. -/
theorem dyadicTribes_sparse_at_inverse_factorial_accuracy (w k q : ℕ)
    (hw : 0 < w) (hk : 0 < k) (hks : 2*k^2 ≤ (2:ℕ)^w)
    (g : Cube (Fin (2^w) × Fin w) → ℝ)
    (hg : (Finset.univ.filter (fun s => walshCoeff g s ≠ 0)).card ≤ q)
    (herr : l2Sq (fun x => tribesSigned x-g x) ≤ Real.exp (-4)/(k.factorial:ℝ)) :
    (((2:ℕ)^w-1:ℕ):ℝ)^k/2 ≤ (q:ℝ) := by
  let m : ℕ := 2^w
  have hfac : 0 < (k.factorial:ℝ) := by positivity
  have hM := (dyadicTribesLayerMass_factorial_bounds w k hw hk hks).1
  have hhalf : Real.exp (-4)/(k.factorial:ℝ) ≤ tribesFourierLayerMass m w k/2 := by
    apply (div_le_iff₀ hfac).mpr
    linarith only [hM]
  have hN := tribes_halfLayer_requires_coefficients m w k q hw hk g hg (herr.trans hhalf)
  have hcard := (dyadicTribesLayer_card_bounds w k (le_of_two_sq_le hks)).1
  rw [tribesFourierLayer_card] at hcard
  have hb : (((m-1:ℕ):ℝ)^k) ≤ ((m.choose k*(m-1)^k:ℕ):ℝ) := by exact_mod_cast hcard
  apply (div_le_div_of_nonneg_right hb (by norm_num)).trans
  exact hN

end
end LeanPapers.LowRankCuts
