import LeanPapers.LowRankCuts.PlantedDNFRisk
import LeanPapers.LowRankCuts.DNFNormalizationRisk

/-! Freezing the auxiliary coordinates transfers the learned error to the
original problem when the fitted predictor has little ancillary correlation. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators

noncomputable section

def ancillaryScore {I J : Type*} [Fintype I] [DecidableEq I] (h : Cube (PlantVariables I J) → ℝ)
    (z : Cube J) : ℝ := average (fun x => h (plantInput x z true))

theorem ancillaryScore_bounded {I J : Type*} [Fintype I] [DecidableEq I]
    {h : Cube (PlantVariables I J) → ℝ} (hh : IsBounded h) : IsBounded (ancillaryScore h) := by
  intro z
  unfold ancillaryScore
  exact (abs_average_le _).trans
    ((average_mono (fun x => hh (plantInput x z true))).trans_eq (average_const _))

theorem avg_ancillary_disagreement {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {g : Cube J → ℝ} {h : Cube (PlantVariables I J) → ℝ} (hg : IsSigned g) (hh : IsSigned h) :
    (average fun x => disagreement g (fun z => h (plantInput x z true))) =
      (1-correlation g (ancillaryScore h))/2 := by
  have hSlice (x : Cube I) : disagreement g (fun z => h (plantInput x z true)) =
      (1-correlation g (fun z => h (plantInput x z true)))/2 :=
    (signedError_eq_disagreement hg (fun z => hh (plantInput x z true))).symm
  simp_rw [hSlice,div_eq_mul_inv,average_mul_const,average_sub,average_const]
  congr 2
  unfold correlation ancillaryScore
  simp_rw [← average_const_mul]
  calc
    _ = average (fun p : Cube I × Cube J => g p.2 * h (plantInput p.1 p.2 true)) :=
      (average_prod (fun p : Cube I × Cube J => g p.2 * h (plantInput p.1 p.2 true))).symm
    _ = average (fun p : Cube J × Cube I => g p.1 * h (plantInput p.2 p.1 true)) :=
      average_equiv (Equiv.prodComm (Cube I) (Cube J))
        (fun p => g p.1 * h (plantInput p.2 p.1 true))
    _ = _ := average_prod (fun p : Cube J × Cube I => g p.1 * h (plantInput p.2 p.1 true))

/-- The additive losses from the arbitrary-label comparator, the trained
output, and ancillary generalization appear explicitly. -/
theorem plantedPrediction_freeze_bound {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : ℕ) (f : Cube I → ℝ) {g : Cube J → ℝ} {h : Cube (PlantVariables I J) → ℝ}
    (hg : IsSigned g) (hh : IsSigned h) {ν γ α : ℝ}
    (hCorr : ∀ c ∈ smallDNFClass J s, |correlation g c| ≤ ν)
    (hAnc : correlation g (ancillaryScore h) ≤ γ)
    (hErr : disagreement (plantedFunction f g) h ≤ smallDNFOpt s (plantedFunction f g)+α) :
    (average fun z => disagreement f (fun x => h (plantInput x z false))) ≤
      smallDNFOpt s f+2*α+(ν+γ)/2 := by
  rw [plantedFunction_disagreement_split,avg_ancillary_disagreement hg hh] at hErr
  have hOpt := (plantedFunction_smallDNFOpt_bounds s f hg hCorr).2
  linarith

/-- If all three error budgets fit, uniformly drawing an auxiliary slice
has probability at least ε/6 of obtaining risk `OPT+ε/2`. -/
theorem plantedPrediction_good_freeze_mass {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : ℕ) (f : Cube I → ℝ) {g : Cube J → ℝ} {h : Cube (PlantVariables I J) → ℝ}
    (hg : IsSigned g) (hh : IsSigned h) {ν γ α ε : ℝ} (hε : ε ≤ 1)
    (hBudget : 2*α+(ν+γ)/2 ≤ ε/4)
    (hCorr : ∀ c ∈ smallDNFClass J s, |correlation g c| ≤ ν)
    (hAnc : correlation g (ancillaryScore h) ≤ γ)
    (hErr : disagreement (plantedFunction f g) h ≤ smallDNFOpt s (plantedFunction f g)+α) :
    ε/6 ≤ average (indicator (fun z : Cube J =>
      disagreement f (fun x => h (plantInput x z false)) ≤ smallDNFOpt s f+ε/2)) := by
  have hOne : smallDNFOpt s f ≤ 1 := by
    obtain ⟨c,hc⟩ := smallDNFClass_nonempty I s
    exact (smallDNFOpt_le f hc).trans ((average_mono (fun x => by split_ifs <;> norm_num)).trans_eq
      (average_const (Ω := Cube I) 1))
  let loss (z : Cube J) := disagreement f (fun x => h (plantInput x z false))
  refine good_slice_mass loss (fun _ => average_nonneg (fun _ => by split_ifs <;> norm_num)) hOne hε ?_
  exact (plantedPrediction_freeze_bound s f hg hh hCorr hAnc hErr).trans (by linarith only [hBudget])

end

end LeanPapers.LowRankCuts
