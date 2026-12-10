import LeanPapers.LowRankCuts.CommonDNFWeakProbability
import LeanPapers.LowRankCuts.WeightedBoosting
import LeanPapers.LowRankCuts.RationalBoosting

/-! The statistical guarantee of the actual finite DNF boosting loop. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)
noncomputable section

abbrev CommonDNFWeakSeed (n s r k : ℕ) (γ : ℚ) :=
  (EnergyTape (Fin (n+1)) (commonDNFGraphSamples (n+1) s r k γ) ×
    EnergyTape (Fin (n+1)) (commonDNFGraphSamples (n+1) s r k γ)) ×
      (CommonDNFTrialTape n s r k γ × CommonDNFValidationTape n s r k γ)

def commonDNFWeakSeedLaw (n s r k : ℕ) (γ : ℚ) : Law (CommonDNFWeakSeed n s r k γ) :=
  (commonDNFGraphLaw (n+1) s r k γ).prod
    ((commonDNFTrialLaw n s r k γ).prod (trialUniformLaw (CommonDNFValidationTape n s r k γ)))

def commonDNFWeakOracle (n s r k : ℕ) (γ : ℚ) (g : Cube (Fin (n+1)) → ℚ)
    (z : CommonDNFWeakSeed n s r k γ) : Cube (Fin (n+1)) → ℚ :=
  let η := commonDNFPrecision (n+1) s r k γ
  let τ := commonDNFThreshold s r k γ
  let bag := observedClosedBag (realCast g) z.1.1 z.1.2 η τ
  commonDNFWeakScore n s r k γ g bag z.2.1 z.2.2

theorem commonDNFWeakOracle_bounded (n s r k : ℕ) (γ : ℚ) (g : Cube (Fin (n+1)) → ℚ)
    (z : CommonDNFWeakSeed n s r k γ) :
    IsBounded (realCast (commonDNFWeakOracle n s r k γ g z)) := by
  unfold commonDNFWeakOracle commonDNFWeakScore rationalDNFWeakFromBags
  apply rationalValidatedTrials_bounded
  intro seed x
  simp only [rationalSpectralWeak,rationalTerminalFinalize,realCast_apply,rationalClip_cast]
  exact abs_clip_le_one _

private theorem boundedRead_signed {n s r k : ℕ} {c : Cube (Fin n) → ℝ} (hc : c ∈ boundedReadClass n s r k) :
    IsSigned c := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := hc
  intro x
  unfold dnfSign
  split <;> simp

private theorem boundedRead_nonempty (n s r k : ℕ) : (boundedReadClass n s r k).Nonempty := by
  let C : Fin 0 → Conjunction (Fin n) := Fin.elim0
  refine ⟨dnfSign Finset.univ (fun i => (C i).holds),0,Nat.zero_le _,C,∅,by simp,?_,rfl⟩
  intro i _
  have hz : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
  rw [hz]
  simp

theorem logarithmicBoost_halfBudget (η : ℝ) :
    let cfg := logarithmicBoostParameters η
    (boostCap η : ℝ)*((1/2:ℝ)^cfg.weakCalls+
      (cfg.weakCalls+1:ℝ)*(19/32:ℝ)^cfg.blocks) ≤ 1/3 := by
  let M := boostCap η
  let A := Nat.log 2 (6*M)+1
  let n := 6*M*(A+1)
  have hM : 0 < M := by dsimp [M,boostCap]; omega
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have hweak : (1/2:ℝ)^A ≤ 1/(6*(M:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      geometric_failure_at_logarithmic_count (p := 1/2) (by norm_num) le_rfl (show 0 < 6*M by positivity)
  have hval : (19/32:ℝ)^(2*(Nat.log 2 n+1)) ≤ 1/(n:ℝ) := by
    rw [pow_mul]
    exact geometric_failure_at_logarithmic_count (p := (19/32)^2) (by norm_num) (by norm_num)
      (show 0 < n by unfold n; positivity)
  have hval' : ((A:ℝ)+1)*(19/32:ℝ)^(2*(Nat.log 2 n+1)) ≤ 1/(6*(M:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hval (show 0 ≤ (A:ℝ)+1 by positivity)
    have he : ((A:ℝ)+1)*(1/(n:ℝ)) = 1/(6*(M:ℝ)) := by dsimp [n]; push_cast; field_simp
    rwa [he] at h
  change (M:ℝ)*((1/2:ℝ)^A+((A:ℝ)+1)*(19/32:ℝ)^(2*(Nat.log 2 n+1))) ≤ 1/3
  refine (mul_le_mul_of_nonneg_left (add_le_add hweak hval') hMp.le).trans_eq ?_
  field_simp
  ring

def commonDNFAgnosticStep (s r k : ℕ) (ε : ℚ) : ℚ := commonDNFTrialScore s r k (ε/8)/8

abbrev CommonDNFTrainingTape (n s r k : ℕ) (ε : ℚ) :=
  Samples (RationalBoostRound (Cube (Fin (n+1))) (CommonDNFWeakSeed n s r k (ε/8))
      (rationalLogarithmicBoostParameters (commonDNFAgnosticStep s r k ε)))
    (rationalBoostCap (commonDNFAgnosticStep s r k ε))

def commonDNFTrainingLaw (n s r k : ℕ) (ε : ℚ) : Law (CommonDNFTrainingTape n s r k ε) :=
  sampleLaw (weightedBoostRoundLaw (Ω := Cube (Fin (n+1))) (commonDNFWeakSeedLaw n s r k (ε/8))
    (rationalLogarithmicBoostParameters (commonDNFAgnosticStep s r k ε)).toReal)
    (rationalBoostCap (commonDNFAgnosticStep s r k ε))

def commonDNFPredict (n s r k : ℕ) (ε : ℚ) (f : Cube (Fin (n+1)) → ℚ)
    (t : CommonDNFTrainingTape n s r k ε) : Cube (Fin (n+1)) → ℚ :=
  rationalBoostPredict (rationalLogarithmicBoostParameters (commonDNFAgnosticStep s r k ε))
    (commonDNFWeakOracle n s r k (ε/8)) f (rationalBoostCap (commonDNFAgnosticStep s r k ε)) t

/-- A confidence level supported by every instance of the logarithmic schedule. -/
def logarithmicBoostConfidenceBudget (confidence : ℝ) : Prop :=
  ∀ η : ℝ,
    let cfg := logarithmicBoostParameters η
    (boostCap η : ℝ)*((1/2:ℝ)^cfg.weakCalls+
      (cfg.weakCalls+1:ℝ)*(19/32:ℝ)^cfg.blocks) ≤ 1-confidence

theorem logarithmicBoostConfidence_two_thirds : logarithmicBoostConfidenceBudget (2/3) := by
  intro η
  exact (logarithmicBoost_halfBudget η).trans (by norm_num)

set_option maxHeartbeats 1800000 in
/-- Any bounded rational weak stage with the stated one-half failure budget
can be composed with the actual rational boosting procedure. -/
theorem rationalDNFBoost_probability_withConfidence {n s r k : ℕ} {ε δ : ℚ} {Z : Type*} [Fintype Z]
    (hδ : 0 < (δ:ℝ)) (hβγ : (δ:ℝ)/2 ≤ ((ε/8:ℚ):ℝ))
    (law : Law Z) (weakQ : (Cube (Fin (n+1)) → ℚ) → Z → Cube (Fin (n+1)) → ℚ)
    (hbounded : ∀ g z, IsBounded (realCast (weakQ g z)))
    (hfailure : ∀ g : Cube (Fin (n+1)) → ℚ, IsBounded (realCast g) →
      ∀ c ∈ boundedReadClass (n+1) s r k, ((ε/8:ℚ):ℝ) ≤ correlation (realCast g) c →
      law.expect (indicator (fun z => correlation (realCast g) (realCast (weakQ g z)) < (δ:ℝ)/2)) ≤ 1/2)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsSigned (realCast f))
    (confidence : ℝ) (budget : logarithmicBoostConfidenceBudget confidence) :
    let η : ℚ := δ/8
    let cfg := rationalLogarithmicBoostParameters η
    let M := rationalBoostCap η
    confidence ≤ (sampleLaw (weightedBoostRoundLaw (Ω := Cube (Fin (n+1))) law cfg.toReal) M).expect
      (indicator (fun z => signedError (realCast f) (realCast (rationalBoostPredict cfg weakQ f M z)) ≤
        sInf (signedError (realCast f) '' boundedReadClass (n+1) s r k) + (ε:ℝ))) := by
  let X := Cube (Fin (n+1))
  let C := boundedReadClass (n+1) s r k
  let γQ : ℚ := ε/8
  let γ : ℝ := γQ
  let β : ℝ := (δ:ℝ)/2
  let η : ℚ := δ/8
  let cfg := rationalLogarithmicBoostParameters η
  let M := rationalBoostCap η
  have hγE : γ = (ε:ℝ)/8 := by simp [γ,γQ]
  let weak : WeakSearch X Z := fun g z =>
    if h : ∃ q, realCast q = g then realCast (weakQ (Classical.choose h) z)
    else if h : ∃ c ∈ C, γ ≤ correlation g c then Classical.choose h else fun _ => 0
  have hcast (g : X → ℚ) (z : Z) :
      realCast (weakQ g z) = weak (realCast g) z := by
    unfold weak
    let hg : ∃ q, realCast q = realCast g := ⟨g,rfl⟩
    have he : Classical.choose hg = g := by
      funext x
      have h := congrFun (Classical.choose_spec hg) x
      change ((Classical.choose hg x : ℚ):ℝ) = ((g x : ℚ):ℝ) at h
      exact_mod_cast h
    rw [dif_pos hg,he]
  have hbound (g : X → ℝ) (z : Z) (_ : IsBounded g) : IsBounded (weak g z) := by
    unfold weak
    split
    · exact hbounded _ _
    · split
      · rename_i h
        exact (boundedRead_signed (Classical.choose_spec h).1).isBounded
      · intro x
        norm_num
  have hsearch (g : X → ℝ) (hb : IsBounded g) (hc : ∃ c ∈ C, γ ≤ correlation g c) :
      law.expect (indicator (fun z => correlation g (weak g z) < β)) ≤ 1/2 := by
    by_cases hq : ∃ q, realCast q = g
    · obtain ⟨q,rfl⟩ := hq
      obtain ⟨d,hd,he⟩ := hc
      have hh := hfailure q hb d hd he
      change law.expect (indicator (fun z => correlation (realCast q)
        (realCast (weakQ q z)) < β)) ≤ 1/2 at hh
      simpa only [hcast] using hh
    · have hd : γ ≤ correlation g (Classical.choose hc) := (Classical.choose_spec hc).2
      have he : indicator (fun z => correlation g (weak g z) < β) = fun _ => 0 := by
        funext z
        have hz : weak g z = Classical.choose hc := by
          simp only [weak, dif_neg hq, dif_pos hc]
        have hN : ¬ correlation g (weak g z) < β := by
          rw [hz]
          exact not_lt_of_ge (hβγ.trans hd)
        exact if_neg hN
      rw [he,Law.expect_const]
      norm_num
  have hη : 0 < (η:ℝ) := by
    have he : (η:ℝ) = (δ:ℝ)/8 := by simp [η]
    rw [he]
    positivity
  have hstep : (cfg.toReal.step:ℝ) = (δ:ℝ)/8 := by simp [cfg,RationalBoostParameters.toReal,
    rationalLogarithmicBoostParameters,η]
  have hβ : 9*cfg.toReal.step/4 ≤ β := by rw [hstep]; unfold β; linarith
  have hηγ := hβ.trans hβγ
  have hcenter : cfg.toReal = logarithmicBoostParameters (η:ℝ) := rationalLogarithmicBoostParameters_eq η
  have hM : M = boostCap (η:ℝ) := rationalBoostCap_eq η
  have hm : 0 < cfg.toReal.blockSize := by rw [hcenter]; simp [logarithmicBoostParameters]
  have hb : 0 < cfg.toReal.blocks := by rw [hcenter]; simp [logarithmicBoostParameters]
  have hsize : 64/(cfg.toReal.step/2)^2 ≤ (cfg.toReal.blockSize:ℝ) := by
    rw [hcenter]
    dsimp [logarithmicBoostParameters]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hRounds : 4/cfg.toReal.step^2 < (M:ℝ) := by
    rw [hcenter,hM]
    dsimp [logarithmicBoostParameters,boostCap]
    push_cast
    linarith [Nat.le_ceil (4/((η:ℝ)^2))]
  have hcBound : ∀ c ∈ C, IsBounded c := fun c hc => (boundedRead_signed hc).isBounded
  have h := weightedBoostPredict_success_withConfidence law cfg.toReal weak hbound C hcBound (realCast f) hf.isBounded
    hsearch (by rw [hcenter]; exact hη) hηγ hβ hm hb hsize M hRounds confidence
    (by rw [hcenter,hM]; exact budget (η:ℝ))
  refine h.trans (Law.expect_mono _ ?_)
  intro z
  have hcastOut := rationalBoostPredict_cast cfg (weakQ) weak hcast f M z
  have hinf := boundedRead_nonempty (n+1) s r k
  have ht : 2*γ ≤ (ε:ℝ) := by rw [hγE]; linarith
  change indicator (fun z => ∀ c ∈ C, signedError (realCast f)
      (boostPredict cfg.toReal weak (realCast f) M z) ≤ signedError (realCast f) c+2*γ) z ≤ _
  unfold indicator
  split
  · rename_i hz
    have hh := signedError_le_inf_add hinf (fun c hc => (hz c hc).trans (add_le_add le_rfl ht))
    rw [if_pos]
    change signedError (realCast f) (realCast (rationalBoostPredict cfg (weakQ)
      f M z)) ≤ _
    rw [hcastOut]
    exact hh
  · split <;> norm_num

theorem rationalDNFBoost_probability {n s r k : ℕ} {ε δ : ℚ} {Z : Type*} [Fintype Z]
    (hδ : 0 < (δ:ℝ)) (hβγ : (δ:ℝ)/2 ≤ ((ε/8:ℚ):ℝ))
    (law : Law Z) (weakQ : (Cube (Fin (n+1)) → ℚ) → Z → Cube (Fin (n+1)) → ℚ)
    (hbounded : ∀ g z, IsBounded (realCast (weakQ g z)))
    (hfailure : ∀ g : Cube (Fin (n+1)) → ℚ, IsBounded (realCast g) →
      ∀ c ∈ boundedReadClass (n+1) s r k, ((ε/8:ℚ):ℝ) ≤ correlation (realCast g) c →
      law.expect (indicator (fun z => correlation (realCast g) (realCast (weakQ g z)) < (δ:ℝ)/2)) ≤ 1/2)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsSigned (realCast f)) :
    let η : ℚ := δ/8
    let cfg := rationalLogarithmicBoostParameters η
    let M := rationalBoostCap η
    2/3 ≤ (sampleLaw (weightedBoostRoundLaw (Ω := Cube (Fin (n+1))) law cfg.toReal) M).expect
      (indicator (fun z => signedError (realCast f) (realCast (rationalBoostPredict cfg weakQ f M z)) ≤
        sInf (signedError (realCast f) '' boundedReadClass (n+1) s r k) + (ε:ℝ))) :=
  rationalDNFBoost_probability_withConfidence hδ hβγ law weakQ hbounded hfailure f hf
    (2/3) logarithmicBoostConfidence_two_thirds

set_option maxHeartbeats 1800000 in
/-- Statistical B.1 on the specified finite training tapes: the full
graph, randomized weak trials, validation, and boosting attain
OPT+ε with probability at least two thirds. -/
theorem commonDNF_agnostic_probability {n s r k : ℕ} (hr : 0 < r) {ε : ℚ}
    (hε : 0 < (ε:ℝ)) (hε' : (ε:ℝ) < 1/2)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsSigned (realCast f)) :
    2/3 ≤ (commonDNFTrainingLaw n s r k ε).expect (indicator (fun z =>
      signedError (realCast f) (realCast (commonDNFPredict n s r k ε f z)) ≤
        sInf (signedError (realCast f) '' boundedReadClass (n+1) s r k)+ (ε:ℝ))) := by
  let γQ : ℚ := ε/8
  let γ : ℝ := γQ
  let δ := commonDNFTrialScore s r k γQ
  let β : ℝ := (δ:ℝ)/2
  have hγE : γ = (ε:ℝ)/8 := by simp [γ,γQ]
  have hγ : 0 < γ := by rw [hγE]; positivity
  have hγ₁ : γ ≤ 1/16 := by rw [hγE]; linarith
  have hγ₂ : γ ≤ 1 := hγ₁.trans (by norm_num)
  have hhit : ((commonDNFHit k γQ):ℝ) = dyadicMass k*γ/8 := commonDNFHit_cast k γQ
  have hnorm : 1 ≤ (commonDNFNorm s r k γ:ℝ) :=
    (preparedWitnessNorm_ge_one _ _ _ (commonDNFMarkRadius_ge_one s r k γ)).trans (commonDNFNorm_bound s r k γ)
  have hδ : 0 < (δ:ℝ) := by
    unfold δ commonDNFTrialScore
    push_cast
    rw [hhit]
    have hm := dyadicMass_pos k
    positivity
  have hβγ : β ≤ γ := by
    let t : ℝ := (commonDNFHit k γQ : ℝ)/(commonDNFNorm s r k γ:ℝ)
    have hh : (commonDNFHit k γQ:ℝ) ≤ γ := by
      rw [hhit]
      have hb := mul_le_mul_of_nonneg_right (dyadicMass_le_one k) hγ.le
      linarith
    have ht₀ : 0 ≤ t := by unfold t; rw [hhit]; have hk := dyadicMass_pos k; positivity
    have ht : t ≤ γ := by
      unfold t
      apply (div_le_iff₀ (show 0 < (commonDNFNorm s r k γ:ℝ) by linarith)).mpr
      exact hh.trans (le_mul_of_one_le_right hγ.le hnorm)
    have hp := mul_le_mul ht (ht.trans hγ₂) ht₀ hγ.le
    have he : β = t^2/128 := by unfold β δ commonDNFTrialScore t; push_cast; ring
    rw [he, pow_two]
    linarith
  exact rationalDNFBoost_probability hδ hβγ (commonDNFWeakSeedLaw n s r k γQ)
    (commonDNFWeakOracle n s r k γQ) (commonDNFWeakOracle_bounded n s r k γQ)
    (fun g hg c hc he => commonDNFWeakScore_failure_half hr γQ hγ hγ₁ g hg c hc he) f hf

end
end LeanPapers.LowRankCuts
