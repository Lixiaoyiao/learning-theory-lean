import LeanPapers.LowRankCuts.PlantedStability
import LeanPapers.LowRankCuts.RandomTableDNF

/-! A quantitative stability signal from the ancillary random table. -/

namespace LeanPapers.LowRankCuts

open scoped Classical

noncomputable section

def plantedNoiseParameter (k : ℕ) : ℝ := 1-((k:ℝ)+1)⁻¹

theorem plantedNoiseParameter_nonneg_le_one (k : ℕ) :
    0 ≤ plantedNoiseParameter k ∧ plantedNoiseParameter k ≤ 1 := by
  unfold plantedNoiseParameter
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (by positivity)⟩
  rw [← one_div,div_le_iff₀ (by positivity)]
  norm_num

theorem plantedNoiseParameter_pow_lower (k : ℕ) :
    Real.exp (-1) ≤ plantedNoiseParameter k ^ k := by
  by_cases hk : k = 0
  · subst k
    rw [pow_zero,Real.exp_le_one_iff]
    norm_num
  · have hkPos : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have h := Real.add_one_le_exp ((k:ℝ)⁻¹)
    have hPow : (1+(k:ℝ)⁻¹)^k ≤ Real.exp 1 := by
      calc
        _ ≤ (Real.exp ((k:ℝ)⁻¹))^k := pow_le_pow_left₀ (by positivity)
          (by simpa only [add_comm] using h) _
        _ = _ := by rw [← Real.exp_nat_mul,mul_inv_cancel₀ hkPos.ne']
    have hInv : (Real.exp 1)⁻¹ ≤ ((1+(k:ℝ)⁻¹)^k)⁻¹ :=
      inv_anti₀ (by positivity) hPow
    rw [← Real.exp_neg,← inv_pow] at hInv
    have hEq : (1+(k:ℝ)⁻¹)⁻¹ = plantedNoiseParameter k := by
      unfold plantedNoiseParameter
      have hK : (k:ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring
    simpa only [hEq] using hInv

private theorem smallDNF_negative_constant (J : Type*) (s : ℕ) :
    (fun _ : Cube J => (-1:ℝ)) ∈ smallDNFClass J s := by
  refine ⟨0,Nat.zero_le _,Fin.elim0,?_⟩
  funext z
  simp [dnfSign]

/-- With the stated high probability over the ancillary table, the planted
function has constant-order stability uniformly in its original branch. -/
theorem plantedRandomTable_noiseStability_failure {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (s : ℕ) (f : Cube I → ℝ) {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    let ρ := plantedNoiseParameter (Fintype.card J)
    eventMass (fun g : Cube (Cube J) =>
      noiseCorrelation ρ (plantedFunction f (tableLabel g)) (plantedFunction f (tableLabel g)) <
        Real.exp (-1)*(1-ν^2)/4) ≤
      2*((3^Fintype.card J+1:ℕ):ℝ)^s * Real.exp (-(Fintype.card (Cube J):ℝ)*ν^2/2) := by
  let k := Fintype.card J
  let ρ := plantedNoiseParameter k
  apply (eventMass_mono ?_).trans (randomTable_smallDNF_corr_tail s hν)
  intro g hFailure
  by_contra! hAll
  have hNeg := hAll _ (smallDNF_negative_constant J s)
  have hMean : |average (tableLabel g)| ≤ ν := by
    simpa only [correlation,mul_neg,mul_one,average_neg,abs_neg] using hNeg
  have hSigned : IsSigned (tableLabel g) := fun z => by cases hz : g z <;> simp [tableLabel,bitValue,hz]
  have hρ := plantedNoiseParameter_nonneg_le_one k
  have hMain := plantedFunction_noiseStability_lower f hSigned hρ.1 hρ.2
  have hSq : (average (tableLabel g))^2 ≤ ν^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hMean _
  have hνSq : ν^2 ≤ 1 := pow_le_one₀ hν.le hν₁
  have hReal : Real.exp (-1)*(1-ν^2)/4 ≤ ρ^k*(1-(average (tableLabel g))^2)/4 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul (plantedNoiseParameter_pow_lower k) (sub_le_sub_left hSq 1)
      (sub_nonneg.mpr hνSq) (pow_nonneg hρ.1 _)
  exact (not_lt_of_ge (hReal.trans hMain)) hFailure

end

end LeanPapers.LowRankCuts
