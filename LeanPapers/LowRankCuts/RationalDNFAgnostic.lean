import LeanPapers.LowRankCuts.CommonDNFAgnostic
import LeanPapers.LowRankCuts.RationalDNFTrials

/-! All schedules and all prediction steps of DNF training use rationals
and natural numbers. Its statistical statement uses the ideal finite tape law. -/

namespace LeanPapers.LowRankCuts
open LeanPapers.DirectSums.Risk (Law)

abbrev RationalDNFWeakSeed (n s r k : ℕ) (γ : ℚ) :=
  RationalCommonDNFGraphTape (n+1) s r k γ ×
    (RationalDNFTrialTape n s r k γ × RationalDNFValidationTape n s r k γ)

noncomputable def rationalDNFWeakSeedLaw (n s r k : ℕ) (γ : ℚ) :
    Law (RationalDNFWeakSeed n s r k γ) :=
  (rationalCommonDNFGraphLaw (n+1) s r k γ).prod
    ((rationalDNFTrialLaw n s r k γ).prod (trialUniformLaw (RationalDNFValidationTape n s r k γ)))

def rationalDNFAgnosticStep (s r k : ℕ) (ε : ℚ) : ℚ := rationalCommonDNFTrialScore s r k (ε/8)/8

abbrev RationalDNFTrainingTape (n s r k : ℕ) (ε : ℚ) :=
  Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalDNFWeakSeed n s r k (ε/8))
      (rationalLogarithmicBoostParameters (rationalDNFAgnosticStep s r k ε)))
    (rationalBoostCap (rationalDNFAgnosticStep s r k ε))

noncomputable def rationalDNFTrainingLaw (n s r k : ℕ) (ε : ℚ) :
    Law (RationalDNFTrainingTape n s r k ε) :=
  let η := rationalDNFAgnosticStep s r k ε
  sampleLaw (weightedBoostRoundLaw (Ω := Cube (Fin (n+1))) (rationalDNFWeakSeedLaw n s r k (ε/8))
    (rationalLogarithmicBoostParameters η).toReal) (rationalBoostCap η)

/-- Execute the entire learner with a fixed finite random tape and numeric schedule. -/
def rationalDNFPredictFromTapes {n rank a m b graphSamples : ℕ} (s r k : ℕ)
    (γ sweepε validationEdge : ℚ) (cfg : RationalBoostParameters) (M : ℕ) (f : Cube (Fin (n+1)) → ℚ)
    (t : Samples (RationalBoostRound (Cube (Fin (n+1)))
      ((EnergyTape (Fin (n+1)) graphSamples × EnergyTape (Fin (n+1)) graphSamples) ×
        (Samples ((Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) a ×
          Samples (Samples (Cube (Fin (n+1))) m) b)) cfg) M) : Cube (Fin (n+1)) → ℚ :=
  rationalBoostPredict cfg
    (fun g z => rationalDNFScoreFromTapes s r k γ sweepε validationEdge g z.1 z.2.1 z.2.2)
    f M t

noncomputable abbrev rationalDNFPredict (n s r k : ℕ) (ε : ℚ) (f : Cube (Fin (n+1)) → ℚ)
    (t : RationalDNFTrainingTape n s r k ε) : Cube (Fin (n+1)) → ℚ :=
  let η := rationalDNFAgnosticStep s r k ε
  rationalBoostPredict (rationalLogarithmicBoostParameters η)
    (fun g z => rationalDNFScore n s r k (ε/8) g z.1 z.2.1 z.2.2)
    f (rationalBoostCap η) t

theorem rationalDNFPredict_eq_execute (n s r k : ℕ) (ε : ℚ) (f : Cube (Fin (n+1)) → ℚ)
    (t : RationalDNFTrainingTape n s r k ε) :
    let γ : ℚ := ε/8
    let η := rationalDNFAgnosticStep s r k ε
    rationalDNFPredict n s r k ε f t =
      rationalDNFPredictFromTapes (n := n) (rank := rationalCommonDNFRank (n+1) s r k γ)
        (a := rationalDNFTrialCount s r k γ) (m := rationalBlockSamples (rationalCommonDNFTrialScore s r k γ/2))
        (b := validationBlockCount (rationalDNFTrialCount s r k γ))
        (graphSamples := rationalCommonDNFGraphSamples (n+1) s r k γ)
        s r k γ (8*(commonDNFHit k γ/rationalCommonDNFNorm s r k γ)) (rationalCommonDNFTrialScore s r k γ)
        (rationalLogarithmicBoostParameters η) (rationalBoostCap η) f t := rfl

theorem rationalDNFScore_bounded (n s r k : ℕ) (γ : ℚ) (g : Cube (Fin (n+1)) → ℚ)
    (z : RationalDNFWeakSeed n s r k γ) :
    IsBounded (realCast (rationalDNFScore n s r k γ g z.1 z.2.1 z.2.2)) := by
  unfold rationalDNFScore rationalDNFScoreFromTapes rationalDNFWeakFromBags
  apply rationalValidatedTrials_bounded
  intro seed x
  simp only [rationalSpectralWeak,rationalTerminalFinalize,realCast_apply,rationalClip_cast]
  exact abs_clip_le_one _

set_option maxHeartbeats 1600000 in
/-- The rational training and prediction program, with its own rational
schedule, attains OPT+ε at any confidence supported by its round budget. -/
theorem rationalDNF_agnostic_probability_withConfidence {n s r k : ℕ} (hr : 0 < r) {ε : ℚ}
    (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) < 1/2)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsSigned (realCast f))
    (confidence : ℝ) (budget : logarithmicBoostConfidenceBudget confidence) :
    confidence ≤ (rationalDNFTrainingLaw n s r k ε).expect (indicator (fun z =>
      signedError (realCast f) (realCast (rationalDNFPredict n s r k ε f z)) ≤
        sInf (signedError (realCast f) '' boundedReadClass (n+1) s r k)+ (ε:ℝ))) := by
  let γQ : ℚ := ε/8
  let γ : ℝ := γQ
  let δ := rationalCommonDNFTrialScore s r k γQ
  let β : ℝ := (δ:ℝ)/2
  have hγE : γ = (ε:ℝ)/8 := by simp [γ,γQ]
  have hγ : 0 < γ := by rw [hγE]; positivity
  have hγ₁ : γ ≤ 1/16 := by rw [hγE]; linarith
  have hγ₂ : γ ≤ 1 := hγ₁.trans (by norm_num)
  let norm : ℝ := rationalCommonDNFNorm s r k γQ
  let q : ℝ := rationalDNFCenterRate s r k γQ
  have hq := rationalDNFCenterRate_budgets s r k γQ
  have hR : 1 ≤ 4/q := (le_div_iff₀ hq.1).mpr (by linarith [hq.2.1])
  have hnorm : 1 ≤ norm := (preparedWitnessNorm_ge_one r γ (4/q) hR).trans
    (rationalCommonDNFNorm_bound s r k hγ hγ₂)
  have hnormp : 0 < norm := by linarith
  have hhit : ((commonDNFHit k γQ):ℝ) = dyadicMass k*γ/8 := commonDNFHit_cast k γQ
  have hhitp : 0 < (commonDNFHit k γQ:ℝ) := by rw [hhit]; have h := dyadicMass_pos k; positivity
  have hδ : 0 < (δ:ℝ) := by
    unfold δ rationalCommonDNFTrialScore
    push_cast
    change 0 < ((commonDNFHit k γQ:ℝ)/norm)^2/64
    positivity
  have ht : ((commonDNFHit k γQ:ℝ)/norm) ≤ γ := by
    apply (div_le_iff₀ hnormp).mpr
    have hb := mul_le_mul_of_nonneg_right (dyadicMass_le_one k) hγ.le
    have h := le_mul_of_one_le_right hγ.le hnorm
    linarith only [hb,h,hhit,hγ]
  have ht₀ := (div_pos hhitp hnormp).le
  have hp := mul_le_mul ht (ht.trans hγ₂) ht₀ hγ.le
  have hβγ : β ≤ γ := by
    unfold β δ rationalCommonDNFTrialScore
    push_cast
    change ((commonDNFHit k γQ:ℝ)/norm)^2/64/2 ≤ γ
    rw [pow_two]
    linarith
  exact rationalDNFBoost_probability_withConfidence hδ hβγ (rationalDNFWeakSeedLaw n s r k γQ)
    (fun g z => rationalDNFScore n s r k γQ g z.1 z.2.1 z.2.2)
    (rationalDNFScore_bounded n s r k γQ)
    (fun g hg c hc he => rationalDNFScore_failure_half hr γQ hγ hγ₁ g hg c hc he) f hf confidence budget

theorem rationalDNF_agnostic_probability {n s r k : ℕ} (hr : 0 < r) {ε : ℚ}
    (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) < 1/2)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsSigned (realCast f)) :
    2/3 ≤ (rationalDNFTrainingLaw n s r k ε).expect (indicator (fun z =>
      signedError (realCast f) (realCast (rationalDNFPredict n s r k ε f z)) ≤
        sInf (signedError (realCast f) '' boundedReadClass (n+1) s r k)+ (ε:ℝ))) :=
  rationalDNF_agnostic_probability_withConfidence hr hε hε' f hf
    (2/3) logarithmicBoostConfidence_two_thirds


end LeanPapers.LowRankCuts
