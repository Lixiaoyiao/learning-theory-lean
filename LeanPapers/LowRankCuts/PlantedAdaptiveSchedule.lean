import LeanPapers.LowRankCuts.PlantedAdaptiveReduction
import LeanPapers.LowRankCuts.RandomTableSchedule
import LeanPapers.LowRankCuts.PlantedNoiseSignal

/-! A scheduled transfer with explicit sample and table budgets. -/

namespace LeanPapers.LowRankCuts

open scoped Classical
open AdaptiveTable PlantedReduction

noncomputable section

theorem plantedAuxiliaryWidth_validation_failure {I : Type*} [Fintype I] [DecidableEq I]
    {N s q : ℕ} (hN : 2 ≤ N) (hs : s ≤ N) (hq : q ≤ N) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 1) (hPrecision : 16/ε ≤ N) (f : Cube I → Bool)
    (next : QueryRule (Cube (Fin (plantedAuxiliaryWidth N))))
    (decode : List Bool → Cube (PlantVariables I (Fin (plantedAuxiliaryWidth N))) → Bool) :
    let k := plantedAuxiliaryWidth N
    let p := sampleLaw (trialUniformLaw (Cube (Fin k))) (normalizationTrials ε+1)
    let p' := sampleLaw (trialUniformLaw (Cube I)) (normalizationValidation ε)
    average (fun g : Cube (Cube (Fin k)) =>
      let h := freeze (predictor next q decode g)
      (p.prod p').expect (indicator (fun tape => smallDNFOpt s (bitValue ∘ f)+ε <
        disagreement (bitValue ∘ f) (bitValue ∘ h (validatedSlice f h tape.1 tape.2))))) ≤
      2/(N:ℝ) + eventMass (trainedBad s f next q decode (ε/32)) + 1/3 := by
  let k := plantedAuxiliaryWidth N
  let ν := ε/16
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hInv : ν⁻¹ ≤ N := by
    have hEq : ν⁻¹ = 16/ε := by dsimp [ν]; field_simp
    exact hEq.le.trans hPrecision
  have hN₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hSize : (N:ℝ)^2 ≤ (2:ℝ)^k := by
    have hHuge : 256*(N:ℝ)^4 ≤ (2:ℝ)^k := by exact_mod_cast (plantedAuxiliaryWidth_tableSize hN).1
    have hm := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (N:ℝ)^2 by nlinarith)
      (sq_nonneg (N:ℝ))
    nlinarith
  have hSeen : (q:ℝ)/(Fintype.card (Cube (Fin k)):ℝ) ≤ ν := by
    have hvN : 1 ≤ (N:ℝ)*ν := (div_le_iff₀ hν).mp (by simpa only [one_div] using hInv)
    have hq' : (q:ℝ) ≤ N := by exact_mod_cast hq
    have hNum : (q:ℝ)*(N:ℝ) ≤ (2:ℝ)^k :=
      (mul_le_mul_of_nonneg_right hq' hNpos.le).trans (by simpa only [← pow_two] using hSize)
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ (N:ℝ)⁻¹ := by
        rw [← one_div,div_le_div_iff₀ (by positivity) hNpos,one_mul]
        exact hNum
      _ ≤ _ := by rw [← one_div,div_le_iff₀ hNpos,mul_comm]; exact hvN
  have hBudget : 2*(ε/32)+(ν+((q:ℝ)/(Fintype.card (Cube (Fin k)):ℝ)+ν))/2 ≤ ε/4 := by
    dsimp [ν] at hSeen ⊢
    linarith
  have h := freezing_and_validation_failure s f next q decode hε₀ hε hν hν hBudget
  have hA := plantedAuxiliaryWidth_tail_bound hN hs hν hInv
  have hB := plantedAuxiliaryWidth_generalization_tail hN hν hInv
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  refine h.trans ?_
  dsimp only at hA
  rw [show (2:ℝ)/(N:ℝ) = (N:ℝ)⁻¹+(N:ℝ)⁻¹ from by rw [div_eq_mul_inv]; ring]
  linarith only [hA,hB]

end

end LeanPapers.LowRankCuts
