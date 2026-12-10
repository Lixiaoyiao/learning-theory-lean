import LeanPapers.LowRankCuts.PlantedDNFTransfer
import LeanPapers.LowRankCuts.AdaptiveTableAveraging
import LeanPapers.LowRankCuts.DNFNormalizationLearner

/-! Combining comparator concentration, learned-predictor concentration,
and independent slice validation in the planted experiment. -/

namespace LeanPapers.LowRankCuts

open scoped Classical

noncomputable section

namespace PlantedReduction

open AdaptiveTable

private theorem signedBitFunction {X : Type*} (f : X → Bool) : IsSigned (bitValue ∘ f) := fun x => by
  cases hx : f x <;> simp [bitValue,hx]

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def predictor (next : QueryRule (Cube J)) (q : ℕ)
    (decode : List Bool → Cube (PlantVariables I J) → Bool) (g : Cube (Cube J)) :
    Cube (PlantVariables I J) → Bool := decode (history next g q)

def trainedBad (s : ℕ) (f : Cube I → Bool) (next : QueryRule (Cube J)) (q : ℕ)
    (decode : List Bool → Cube (PlantVariables I J) → Bool) (α : ℝ) (g : Cube (Cube J)) : Prop :=
  let F := plantedFunction (bitValue ∘ f) (tableLabel g)
  smallDNFOpt s F+α < disagreement F (bitValue ∘ predictor next q decode g)

def freeze {I J : Type*} (h : Cube (PlantVariables I J) → Bool) (z : Cube J) (x : Cube I) : Bool :=
  h (plantInput x z false)

def goodFrozenSlice (s : ℕ) (f : Cube I → Bool)
    (h : Cube (PlantVariables I J) → Bool) (ε : ℝ) (z : Cube J) : Prop :=
  disagreement (bitValue ∘ f) (bitValue ∘ freeze h z) ≤ smallDNFOpt s (bitValue ∘ f)+ε/2

set_option maxHeartbeats 1000000 in
/-- The trained predictor has a useful fraction of auxiliary slices, except
on the union of the three explicit failure events. Its training transcript
may depend adaptively on earlier table entries. -/
theorem freezing_failure (s : ℕ) (f : Cube I → Bool) (next : QueryRule (Cube J)) (q : ℕ)
    (decode : List Bool → Cube (PlantVariables I J) → Bool) {ε α ν μ : ℝ}
    (hε : ε ≤ 1) (hν : 0 < ν) (hμ : 0 < μ)
    (hBudget : 2*α+(ν+((q:ℝ)/(Fintype.card (Cube J):ℝ)+μ))/2 ≤ ε/4) :
    eventMass (fun g : Cube (Cube J) => average (indicator
      (goodFrozenSlice s f (predictor next q decode g) ε)) < ε/6) ≤
      2*((3^Fintype.card J+1:ℕ):ℝ)^s * Real.exp (-(Fintype.card (Cube J):ℝ)*ν^2/2) +
      2*Real.exp (-(Fintype.card (Cube J):ℝ)*μ^2/2) + eventMass (trainedBad s f next q decode α) := by
  let B₁ (g : Cube (Cube J)) := ∃ c ∈ smallDNFClass J s, ν < |correlation (tableLabel g) c|
  let score (r : List Bool) := ancillaryScore (bitValue ∘ decode r)
  let γ := (q:ℝ)/(Fintype.card (Cube J):ℝ)+μ
  let B₂ (g : Cube (Cube J)) := γ < |correlation (tableLabel g) (score (history next g q))|
  let B₃ := trainedBad s f next q decode α
  have hSub (g : Cube (Cube J)) (hg : average (indicator
      (goodFrozenSlice s f (predictor next q decode g) ε)) < ε/6) : (B₁ g ∨ B₂ g) ∨ B₃ g := by
    by_contra hGood
    have hNot := not_or.mp hGood
    have hNot₁ := not_or.mp hNot.1
    have hUniform (c : Cube J → ℝ) (hc : c ∈ smallDNFClass J s) : |correlation (tableLabel g) c| ≤ ν :=
      le_of_not_gt (fun h => hNot₁.1 ⟨c,hc,h⟩)
    let out := bitValue ∘ predictor next q decode g
    have hTest : correlation (tableLabel g) (ancillaryScore out) ≤ γ :=
      (le_abs_self _).trans (le_of_not_gt hNot₁.2)
    have hLearn : disagreement (plantedFunction (bitValue ∘ f) (tableLabel g)) out ≤
        smallDNFOpt s (plantedFunction (bitValue ∘ f) (tableLabel g))+α := le_of_not_gt hNot.2
    have hOut : IsSigned out := signedBitFunction (predictor next q decode g)
    have hMass := plantedPrediction_good_freeze_mass s (bitValue ∘ f)
      (g := tableLabel g) (h := out) (ν := ν) (γ := γ) (α := α)
      (signedBitFunction g) hOut hε hBudget hUniform hTest hLearn
    exact (not_lt_of_ge hMass) hg
  refine (eventMass_mono hSub).trans ((eventMass_or_le _ _).trans ?_)
  have hBad₁ := randomTable_smallDNF_corr_tail (J := J) s hν
  have hBad₂ : eventMass B₂ ≤ 2*Real.exp (-(Fintype.card (Cube J):ℝ)*μ^2/2) :=
    adaptiveTable_decoded_corr_abs_tail next q score
      (fun r => ancillaryScore_bounded (signedBitFunction (decode r)).isBounded) hμ
  exact add_le_add_left ((eventMass_or_le _ _).trans (add_le_add hBad₁ hBad₂)) _

set_option maxHeartbeats 1000000 in
/-- The reduction's selected frozen predictor uses the trained output and
a fresh labeled validation batch. The displayed bound includes the actual
random table, the learned-output tail, and the validation failure. -/
theorem freezing_and_validation_failure (s : ℕ) (f : Cube I → Bool)
    (next : QueryRule (Cube J)) (q : ℕ) (decode : List Bool → Cube (PlantVariables I J) → Bool)
    {ε α ν μ : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1) (hν : 0 < ν) (hμ : 0 < μ)
    (hBudget : 2*α+(ν+((q:ℝ)/(Fintype.card (Cube J):ℝ)+μ))/2 ≤ ε/4) :
    let a := normalizationTrials ε
    let m := normalizationValidation ε
    let p := sampleLaw (trialUniformLaw (Cube J)) (a+1)
    let p' := sampleLaw (trialUniformLaw (Cube I)) m
    average (fun g : Cube (Cube J) =>
      let h := freeze (predictor next q decode g)
      (p.prod p').expect (indicator (fun tape => smallDNFOpt s (bitValue ∘ f)+ε <
        disagreement (bitValue ∘ f) (bitValue ∘ h (validatedSlice f h tape.1 tape.2))))) ≤
      2*((3^Fintype.card J+1:ℕ):ℝ)^s * Real.exp (-(Fintype.card (Cube J):ℝ)*ν^2/2) +
      2*Real.exp (-(Fintype.card (Cube J):ℝ)*μ^2/2) + eventMass (trainedBad s f next q decode α) + 1/3 := by
  let a := normalizationTrials ε
  let m := normalizationValidation ε
  let p := sampleLaw (trialUniformLaw (Cube J)) (a+1)
  let p' := sampleLaw (trialUniformLaw (Cube I)) m
  let e := smallDNFOpt s (bitValue ∘ f)
  let B (g : Cube (Cube J)) := average (indicator (goodFrozenSlice s f (predictor next q decode g) ε)) < ε/6
  obtain ⟨hm,hProb⟩ := normalization_schedule_failure_third hε₀ hε
  let bad (g : Cube (Cube J)) (tape : Samples (Cube J) (a+1) × Samples (Cube I) m) :=
    let h := freeze (predictor next q decode g)
    e+ε < disagreement (bitValue ∘ f) (bitValue ∘ h (validatedSlice f h tape.1 tape.2))
  have hBound (g : Cube (Cube J)) : (p.prod p').expect (indicator (bad g)) ≤ indicator B g+1/3 := by
    by_cases hB : B g
    · rw [indicator,if_pos hB]
      exact ((p.prod p').expect_le_one (indicator (bad g))
        (fun t => by unfold indicator; split_ifs <;> norm_num)).trans (by norm_num)
    · rw [indicator,if_neg hB,zero_add]
      have h0 := validatedSlice_failure f (freeze (predictor next q decode g))
        (e := e+ε/2) (η := ε/4) (α := ε/6) (le_of_not_gt hB) (by positivity) a hm
      have hE : e+ε/2+2*(ε/4) = e+ε := by ring
      rw [hE] at h0
      exact h0.trans hProb
  change average (fun g => (p.prod p').expect (indicator (bad g))) ≤ _
  refine (average_mono hBound).trans ?_
  rw [average_add,average_const]
  exact add_le_add_left (freezing_failure s f next q decode hε hν hμ hBudget) _

end PlantedReduction

end

end LeanPapers.LowRankCuts
