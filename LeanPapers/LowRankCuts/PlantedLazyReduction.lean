import LeanPapers.LowRankCuts.PlantedAdaptiveSchedule
import LeanPapers.LowRankCuts.LazyAdaptiveTable

/-! The planted reduction can simulate its table with only a finite query cache. -/

namespace LeanPapers.LowRankCuts

open scoped Classical
open AdaptiveTable PlantedReduction
open LeanPapers.DirectSums.Risk (Law)

noncomputable section

/-- At most one key and bit are added per query round. -/
theorem lazyReplay_cache_length_le {Ω : Type*} [DecidableEq Ω]
    (next : QueryRule Ω) (draw : ℕ → Ω → Bool) (q : ℕ) :
    (lazyReplay next draw q).entries.length ≤ q := by
  induction q with
  | zero => simp [lazyReplay]
  | succ q ih =>
    unfold lazyReplay lazyStep
    split
    · exact ih.trans (Nat.le_succ _)
    · split
      · exact ih.trans (Nat.le_succ _)
      · exact Nat.succ_le_succ ih

private theorem lazyReplay_eventMass_with_validation {Ω V : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype V]
    (next : QueryRule Ω) (q : ℕ) (p : Law V) (P : List Bool → V → Prop) :
    (average fun t : Cube (Fin q) => p.expect (indicator (P (lazyReplay next (tapeDraw t) q).record))) =
      average (fun g : Cube Ω => p.expect (indicator (P (history next g q)))) := by
  unfold Law.expect
  simp_rw [average_finset_sum,average_const_mul]
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg (fun c => p.mass v*c)
  exact lazyReplay_eventMass_eq next q (fun r => P r v)

/-- Actual lazy-table training, frozen prediction, and independent label
validation. No ancillary-table entries are needed at prediction time. -/
theorem plantedAuxiliaryWidth_lazy_validation_failure {I : Type*} [Fintype I] [DecidableEq I]
    {N s q : ℕ} (hN : 2 ≤ N) (hs : s ≤ N) (hq : q ≤ N) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 1) (hPrecision : 16/ε ≤ N) (f : Cube I → Bool)
    (next : QueryRule (Cube (Fin (plantedAuxiliaryWidth N))))
    (decode : List Bool → Cube (PlantVariables I (Fin (plantedAuxiliaryWidth N))) → Bool) :
    let k := plantedAuxiliaryWidth N
    let p := sampleLaw (trialUniformLaw (Cube (Fin k))) (normalizationTrials ε+1)
    let p' := sampleLaw (trialUniformLaw (Cube I)) (normalizationValidation ε)
    average (fun tape : Cube (Fin q) =>
      let h := freeze (decode (lazyReplay next (tapeDraw tape) q).record)
      (p.prod p').expect (indicator (fun v => smallDNFOpt s (bitValue ∘ f)+ε <
        disagreement (bitValue ∘ f) (bitValue ∘ h (validatedSlice f h v.1 v.2))))) ≤
      2/(N:ℝ) + eventMass (trainedBad s f next q decode (ε/32)) + 1/3 := by
  let k := plantedAuxiliaryWidth N
  let p := sampleLaw (trialUniformLaw (Cube (Fin k))) (normalizationTrials ε+1)
  let p' := sampleLaw (trialUniformLaw (Cube I)) (normalizationValidation ε)
  let P (r : List Bool) (v : Samples (Cube (Fin k)) (normalizationTrials ε+1) ×
      Samples (Cube I) (normalizationValidation ε)) : Prop :=
    let h := freeze (decode r)
    smallDNFOpt s (bitValue ∘ f)+ε <
      disagreement (bitValue ∘ f) (bitValue ∘ h (validatedSlice f h v.1 v.2))
  change average (fun tape : Cube (Fin q) =>
    (p.prod p').expect (indicator (P (lazyReplay next (tapeDraw tape) q).record))) ≤ _
  rw [lazyReplay_eventMass_with_validation next q (p.prod p') P]
  exact plantedAuxiliaryWidth_validation_failure hN hs hq hε₀ hε hPrecision f next decode

end

end LeanPapers.LowRankCuts
