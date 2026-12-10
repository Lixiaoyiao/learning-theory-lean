import LeanPapers.LowRankCuts.FairTapeSuccess
import LeanPapers.LowRankCuts.FairPoolLaw
import LeanPapers.LowRankCuts.BinaryDNFAgnostic

/-! A complete fair-bit realization of the DNF learner's training tape. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law)

def fairProductSampler {A B X Y : Type*} (f : A → Option X) (g : B → Option Y) (z : A × B) :
    Option (X × Y) :=
  fairOptionProd (f z.1) (g z.2)

theorem fairProductSampler_expect {A B X Y : Type*}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (p : Law A) (q : Law B) (p₀ : Law X) (q₀ : Law Y)
    (f : A → Option X) (g : B → Option Y) (a b : ℝ)
    (hf : ∀ x, p.expect (indicator (fun z => f z = some x)) = a * p₀.mass x)
    (hg : ∀ y, q.expect (indicator (fun z => g z = some y)) = b * q₀.mass y) (z : X × Y) :
    (p.prod q).expect (indicator (fun x => fairProductSampler f g x = some z)) = (a*b)*(p₀.prod q₀).mass z := by
  change (p.prod q).expect (indicator (fun x => fairOptionProd (f x.1) (g x.2) = some z)) = _
  rw [fairOptionProd_expect, hf, hg]
  change (a*p₀.mass z.1)*(b*q₀.mass z.2) = (a*b)*(p₀.mass z.1*q₀.mass z.2)
  ring

private theorem fairPureSampler_expect {X : Type*} [Fintype X] (p : Law X) (x : X) :
    p.expect (indicator (fun y => some y = some x)) = 1 * p.mass x := by
  classical
  simp [Law.expect, indicator, mul_ite]

def fairCenterSampler (I : Type*) [Fintype I] (q : ℚ) (cap : ℕ) (tape : FairCenterTape I q cap) :
    Option (I → Bool) :=
  fairOptionPi (fairCenterBits q cap tape)

theorem fairCenterSampler_expect (I : Type*) [Fintype I] [DecidableEq I]
    (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (cap : ℕ) (z : I → Bool) :
    (fairCenterTapeLaw q cap).expect (indicator (fun t => fairCenterSampler I q cap t = some z)) =
      fairRationalBernoulliSuccessMass q cap ^ Fintype.card I *
        (Law.pi (fun _ : I => dnfCenterLaw (q : ℝ) (by exact_mod_cast hq) (by exact_mod_cast hq'))).mass z := by
  have he : (fun t => fairCenterSampler I q cap t = some z) = (fun t => ∀ i, fairCenterBits q cap t i = some (z i)) :=
    funext (fun _ => propext (fairOptionPi_some_iff _ _))
  rw [he]
  exact fairCenterBits_mass q hq hq' cap z

abbrev DNFFairSpectralTape (n s r k : ℕ) (γ : ℚ) :=
  RationalSweepSeed n (rationalCommonDNFRank (n+1) s r k γ)
    (8 * (commonDNFHit k γ / rationalCommonDNFNorm s r k γ))

abbrev DNFFairTrialTape (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :=
  Samples (FairCenterTape (Fin (n+1)) (rationalDNFCenterRate s r k γ) cap × DNFFairSpectralTape n s r k γ)
    (rationalDNFTrialCount s r k γ)

noncomputable def dnfFairSpectralLaw (n s r k : ℕ) (γ : ℚ) : Law (DNFFairSpectralTape n s r k γ) :=
  fairSpectralPoolLaw n (rationalCommonDNFRank (n+1) s r k γ)
    (8 * (commonDNFHit k γ / rationalCommonDNFNorm s r k γ))

noncomputable def dnfFairTrialLaw (n s r k : ℕ) (γ : ℚ) (cap : ℕ) : Law (DNFFairTrialTape n s r k γ cap) :=
  sampleLaw ((fairCenterTapeLaw _ cap).prod (dnfFairSpectralLaw n s r k γ)) (rationalDNFTrialCount s r k γ)

noncomputable def dnfFairTrialSuccess (n s r k : ℕ) (γ : ℚ) (cap : ℕ) : ℝ :=
  (fairRationalBernoulliSuccessMass (rationalDNFCenterRate s r k γ) cap ^ (n+1)) ^
    rationalDNFTrialCount s r k γ

theorem dnfFairTrialTape_expect (n s r k : ℕ) (γ : ℚ) (cap : ℕ) (z : RationalDNFTrialTape n s r k γ) :
    let q := rationalDNFCenterRate s r k γ
    let draw := fairMapSamples (fairProductSampler (fairCenterSampler (Fin (n+1)) q cap)
      (some (α := DNFFairSpectralTape n s r k γ))) (rationalDNFTrialCount s r k γ)
    (dnfFairTrialLaw n s r k γ cap).expect (indicator (fun tape => draw tape = some z)) =
      dnfFairTrialSuccess n s r k γ cap * (rationalDNFTrialLaw n s r k γ).mass z := by
  let q := rationalDNFCenterRate s r k γ
  let p := (fairCenterTapeLaw (I := Fin (n+1)) q cap).prod (dnfFairSpectralLaw n s r k γ)
  have hq := rationalDNFCenterRate_budgets s r k γ
  let p₀ := (Law.pi (fun _ : Fin (n+1) => dnfCenterLaw (q : ℝ) hq.1.le hq.2.1)).prod
    (trialUniformLaw (DNFFairSpectralTape n s r k γ))
  let φ := fairProductSampler (fairCenterSampler (Fin (n+1)) q cap) (some (α := DNFFairSpectralTape n s r k γ))
  let u := fairRationalBernoulliSuccessMass q cap ^ (n+1)
  have h (x : (Fin (n+1) → Bool) × DNFFairSpectralTape n s r k γ) :
      p.expect (indicator (fun t => φ t = some x)) = u * p₀.mass x := by
    have hc := fairCenterSampler_expect (Fin (n+1)) q (by exact_mod_cast hq.1.le) (by exact_mod_cast hq.2.1) cap
    unfold p dnfFairSpectralLaw
    rw [fairSpectralPoolLaw_eq_uniform]
    simpa only [mul_one, Fintype.card_fin] using (fairProductSampler_expect _ _ _ _ _ _ _ 1 hc
      (fairPureSampler_expect (trialUniformLaw (DNFFairSpectralTape n s r k γ))) x)
  exact fairMapSamples_expect p p₀ φ u h _ z

abbrev DNFFairWeakTape (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :=
  FairRationalGraphTape (n+1) s r k γ cap ×
    (DNFFairTrialTape n s r k γ cap × RationalDNFValidationTape n s r k γ)

noncomputable def dnfFairWeakLaw (n s r k : ℕ) (γ : ℚ) (cap : ℕ) : Law (DNFFairWeakTape n s r k γ cap) :=
  (fairRationalGraphTapeLaw (n+1) s r k γ cap).prod ((dnfFairTrialLaw n s r k γ cap).prod
    (fairPooledCubeLaw (n+1) (rationalBlockSamples (rationalCommonDNFTrialScore s r k γ / 2))
      (validationBlockCount (rationalDNFTrialCount s r k γ))))

noncomputable def dnfFairWeakSuccess (n s r k : ℕ) (γ : ℚ) (cap : ℕ) : ℝ :=
  let α := rationalCommonDNFNoise s r k γ
  let M := rationalCommonDNFGraphSamples (n+1) s r k γ
  ((fairRationalBernoulliSuccessMass ((1 - α) / 2) cap ^ (n+1)) ^ M *
    (fairRationalBernoulliSuccessMass ((1 - α^2) / 2) cap ^ (n+1)) ^ M) *
    dnfFairTrialSuccess n s r k γ cap

macro "dnfFairWeakSampler(" n:term "," s:term "," r:term "," k:term "," edge:term "," cap:term ")" : term =>
  `(let α := rationalCommonDNFNoise $s $r $k $edge
     let q := rationalDNFCenterRate $s $r $k $edge
     let M := rationalCommonDNFGraphSamples ($n+1) $s $r $k $edge
     let a := rationalDNFTrialCount $s $r $k $edge
     fairProductSampler (fairGraphSamplePair (Fin ($n+1)) α (α^2) M $cap)
       (fairProductSampler (fairMapSamples (fairProductSampler (fairCenterSampler (Fin ($n+1)) q $cap)
         (some (α := DNFFairSpectralTape $n $s $r $k $edge))) a)
         (some (α := RationalDNFValidationTape $n $s $r $k $edge))))
set_option maxHeartbeats 500000 in
theorem dnfFairWeakTape_expect (n s r k : ℕ) (γ : ℚ) (cap : ℕ) (z : RationalDNFWeakSeed n s r k γ) :
    (dnfFairWeakLaw n s r k γ cap).expect (indicator (fun tape => dnfFairWeakSampler(n,s,r,k,γ,cap) tape = some z)) =
      dnfFairWeakSuccess n s r k γ cap * (rationalDNFWeakSeedLaw n s r k γ).mass z := by
  unfold dnfFairWeakLaw dnfFairWeakSuccess rationalDNFWeakSeedLaw
  rw [fairPooledCubeLaw_eq_uniform]
  have ht := dnfFairTrialTape_expect n s r k γ cap
  have hg := fairRationalGraphSamples_expect (n+1) s r k γ cap
  refine fairProductSampler_expect _ _ _ _ _ _ _ _ hg ?_ z
  intro v
  simpa only [mul_one] using fairProductSampler_expect _ _ _ _ _ _ _ 1 ht
    (fairPureSampler_expect (trialUniformLaw (RationalDNFValidationTape n s r k γ))) v

abbrev DNFFairRoundTape (n s r k : ℕ) (γ : ℚ) (cap : ℕ) (cfg : RationalBoostParameters) :=
  RationalBoostRound (Cube (Fin (n+1))) (DNFFairWeakTape n s r k γ cap) cfg

noncomputable def dnfFairRoundLaw (n s r k : ℕ) (γ : ℚ) (cap : ℕ) (cfg : RationalBoostParameters) :
    Law (DNFFairRoundTape n s r k γ cap cfg) :=
  (sampleLaw (dnfFairWeakLaw n s r k γ cap) cfg.weakCalls).prod
    (fairPooledCubeLaw (n+1) cfg.blockSize cfg.blocks)

macro "dnfFairRoundSampler(" n:term "," s:term "," r:term "," k:term "," edge:term "," cap:term "," cfg:term ")" : term =>
  `(fairProductSampler (fairMapSamples dnfFairWeakSampler($n, $s, $r, $k, $edge, $cap) ($cfg).weakCalls)
     (some (α := Samples (Samples (Cube (Fin ($n+1))) ($cfg).blockSize) ($cfg).blocks)))
set_option maxHeartbeats 500000 in
theorem dnfFairRoundTape_expect (n s r k : ℕ) (γ : ℚ) (cap : ℕ) (cfg : RationalBoostParameters)
    (z : RationalBoostRound (Cube (Fin (n+1))) (RationalDNFWeakSeed n s r k γ) cfg) :
    (dnfFairRoundLaw n s r k γ cap cfg).expect
      (indicator (fun tape => dnfFairRoundSampler(n,s,r,k,γ,cap,cfg) tape = some z)) =
      dnfFairWeakSuccess n s r k γ cap ^ cfg.weakCalls *
        (weightedBoostRoundLaw (Ω := Cube (Fin (n+1))) (rationalDNFWeakSeedLaw n s r k γ) cfg.toReal).mass z := by
  unfold dnfFairRoundLaw weightedBoostRoundLaw
  rw [fairPooledCubeLaw_eq_uniform]
  have hw := fairMapSamples_expect _ _ _ _ (dnfFairWeakTape_expect n s r k γ cap) cfg.weakCalls
  simpa only [mul_one] using fairProductSampler_expect _ _ _ _ _ _ _ 1 hw
    (fairPureSampler_expect (trialUniformLaw (Samples (Samples (Cube (Fin (n+1))) cfg.blockSize) cfg.blocks))) z

abbrev DNFFairTrainingTape (n s r k : ℕ) (ε : ℚ) (cap : ℕ) :=
  let η := rationalDNFAgnosticStep s r k ε
  Samples (DNFFairRoundTape n s r k (ε/8) cap (rationalLogarithmicBoostParameters η)) (rationalBoostCap η)

noncomputable def dnfFairTrainingLaw (n s r k : ℕ) (ε : ℚ) (cap : ℕ) : Law (DNFFairTrainingTape n s r k ε cap) :=
  let η := rationalDNFAgnosticStep s r k ε
  sampleLaw (dnfFairRoundLaw n s r k (ε/8) cap (rationalLogarithmicBoostParameters η)) (rationalBoostCap η)

macro "dnfFairTrainingSampler(" n:term "," s:term "," r:term "," k:term "," eps:term "," cap:term ")" : term =>
  `(let η := rationalDNFAgnosticStep $s $r $k $eps;
     fairMapSamples (dnfFairRoundSampler($n, $s, $r, $k, ($eps / 8), $cap, rationalLogarithmicBoostParameters η)) (rationalBoostCap η))
noncomputable def dnfFairTrainingSuccess (n s r k : ℕ) (ε : ℚ) (cap : ℕ) : ℝ :=
  let η := rationalDNFAgnosticStep s r k ε
  let cfg := rationalLogarithmicBoostParameters η
  (dnfFairWeakSuccess n s r k (ε/8) cap ^ cfg.weakCalls) ^ rationalBoostCap η

set_option maxHeartbeats 500000 in
theorem dnfFairTrainingTape_expect (n s r k : ℕ) (ε : ℚ) (cap : ℕ) (z : RationalDNFTrainingTape n s r k ε) :
    (dnfFairTrainingLaw n s r k ε cap).expect
      (indicator (fun tape => dnfFairTrainingSampler(n,s,r,k,ε,cap) tape = some z)) =
      dnfFairTrainingSuccess n s r k ε cap * (rationalDNFTrainingLaw n s r k ε).mass z :=
  fairMapSamples_expect _ _ _ _ (dnfFairRoundTape_expect n s r k (ε/8) cap
    (rationalLogarithmicBoostParameters (rationalDNFAgnosticStep s r k ε))) _ z

theorem dnfFairTrainingTape_success_expect (n s r k : ℕ) (ε : ℚ) (cap : ℕ)
    (g : RationalDNFTrainingTape n s r k ε → ℝ) :
    (dnfFairTrainingLaw n s r k ε cap).expect (fun t => (dnfFairTrainingSampler(n,s,r,k,ε,cap) t).elim 0 g) =
      dnfFairTrainingSuccess n s r k ε cap * (rationalDNFTrainingLaw n s r k ε).expect g :=
  fairTape_success_expect _ _ _ _ (dnfFairTrainingTape_expect n s r k ε cap) g

end LeanPapers.LowRankCuts




