import LeanPapers.LowRankCuts.FairDNFTrainingTape

/-! Geometric truncation loss for the complete fair-bit DNF training sampler. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law)

private def FairBudget (cap count : ℕ) (acceptance : ℝ) : Prop :=
  0 ≤ acceptance ∧ acceptance ≤ 1 ∧ 1 - acceptance ≤ (count : ℝ) * (1/2 : ℝ)^cap

namespace FairBudget

private theorem bernoulli (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (cap : ℕ) :
    FairBudget cap 1 (fairRationalBernoulliSuccessMass q cap) := by
  obtain ⟨h₁,h₂⟩ := fairBernoulli_successMass_bounds q hq hq' cap
  have hp : (1/2 : ℝ)^cap ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by linarith, h₂, by push_cast; linarith⟩

private theorem mul {cap a b : ℕ} {p q : ℝ} (hp : FairBudget cap a p) (hq : FairBudget cap b q) :
    FairBudget cap (a+b) (p*q) := by
  obtain ⟨hp₀, hp₁, hp₂⟩ := hp
  obtain ⟨hq₀, hq₁, hq₂⟩ := hq
  refine ⟨mul_nonneg hp₀ hq₀, mul_le_one₀ hp₁ hq₀ hq₁, ?_⟩
  calc
    1-p*q ≤ (1-p)+(1-q) := fair_one_sub_mul_le hp₁ hq₁
    _ ≤ (a : ℝ) * (1/2 : ℝ)^cap + (b : ℝ) * (1/2 : ℝ)^cap := add_le_add hp₂ hq₂
    _ = _ := by push_cast; ring

private theorem pow {cap a : ℕ} {p : ℝ} (hp : FairBudget cap a p) (n : ℕ) :
    FairBudget cap (a*n) (p^n) := by
  obtain ⟨hp₀, hp₁, hp₂⟩ := hp
  refine ⟨pow_nonneg hp₀ n, pow_le_one₀ hp₀ hp₁, ?_⟩
  calc
    1 - p^n ≤ (n : ℝ) * (1-p) := fair_one_sub_pow_le_mul hp₀ hp₁ n
    _ ≤ (n : ℝ) * ((a : ℝ) * (1/2 : ℝ)^cap) := mul_le_mul_of_nonneg_left hp₂ (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

end FairBudget

def dnfFairWeakBiasedDraws (n s r k : ℕ) (γ : ℚ) : ℕ :=
  (n+1) * rationalCommonDNFGraphSamples (n+1) s r k γ +
    (n+1) * rationalCommonDNFGraphSamples (n+1) s r k γ +
    (n+1) * rationalDNFTrialCount s r k γ

def dnfFairTrainingBiasedDraws (n s r k : ℕ) (ε : ℚ) : ℕ :=
  let η := rationalDNFAgnosticStep s r k ε
  let cfg := rationalLogarithmicBoostParameters η
  dnfFairWeakBiasedDraws n s r k (ε/8) * cfg.weakCalls * rationalBoostCap η

private theorem dnfFairWeakSuccess_bound (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :
    FairBudget cap (dnfFairWeakBiasedDraws n s r k γ) (dnfFairWeakSuccess n s r k γ cap) := by
  let α := rationalCommonDNFNoise s r k γ
  let q := rationalDNFCenterRate s r k γ
  let M := rationalCommonDNFGraphSamples (n+1) s r k γ
  let a := rationalDNFTrialCount s r k γ
  have hp : (0 : ℝ) < α ∧ (α : ℝ) < 1 := by
    simpa only [α, rationalCommonDNFNoise, rationalDNFGraphNoise_cast] using
      ⟨(dnfGraphNoise_budget (rationalDNFDegree s r k γ)).1,
        (dnfGraphNoise_budget (rationalDNFDegree s r k γ)).2.1⟩
  have hα : 0 < α ∧ α < 1 := ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hα₂ : α^2 ≤ 1 := by nlinarith [mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)]
  have hq := rationalDNFCenterRate_budgets s r k γ
  have h₁ := FairBudget.bernoulli ((1 - α) / 2) (by linarith [hα.2]) (by linarith [hα.1]) cap
  have h₂ := FairBudget.bernoulli ((1 - α^2) / 2) (by linarith) (by nlinarith [sq_nonneg α]) cap
  have h₃ := FairBudget.bernoulli q (by exact_mod_cast hq.1.le) (by exact_mod_cast hq.2.1) cap
  simpa only [one_mul] using (((h₁.pow (n+1)).pow M).mul ((h₂.pow (n+1)).pow M)).mul ((h₃.pow (n+1)).pow a)

private theorem dnfFairTrainingSuccess_bound (n s r k : ℕ) (ε : ℚ) (cap : ℕ) :
    FairBudget cap (dnfFairTrainingBiasedDraws n s r k ε) (dnfFairTrainingSuccess n s r k ε cap) :=
  ((dnfFairWeakSuccess_bound n s r k (ε/8) cap).pow
    (rationalLogarithmicBoostParameters (rationalDNFAgnosticStep s r k ε)).weakCalls).pow
    (rationalBoostCap (rationalDNFAgnosticStep s r k ε))

theorem dnfFairTrainingTape_failure_bound (n s r k : ℕ) (ε : ℚ) (cap : ℕ) :
    (dnfFairTrainingLaw n s r k ε cap).expect
      (indicator (fun t => dnfFairTrainingSampler(n,s,r,k,ε,cap) t = none)) ≤
      (dnfFairTrainingBiasedDraws n s r k ε : ℝ) * (1/2 : ℝ)^cap := by
  rw [fairTape_failure_mass _ _ _ _ (dnfFairTrainingTape_expect n s r k ε cap)]
  exact (dnfFairTrainingSuccess_bound n s r k ε cap).2.2

def dnfFairTrainingCap (n s r k : ℕ) (ε : ℚ) (slack : ℕ) : ℕ :=
  unsignedBits (dnfFairTrainingBiasedDraws n s r k ε) + slack

theorem fairTrainingCap_scale (N slack : ℕ) :
    (N : ℝ) * (1/2 : ℝ) ^ (unsignedBits N + slack) ≤ (1/2 : ℝ)^slack := by
  have hN : (N : ℝ) ≤ 2 ^ unsignedBits N := by exact_mod_cast (unsignedBits_spec N).le
  have hpow : 0 < (2 : ℝ) ^ unsignedBits N := by positivity
  have h : (N : ℝ) * (1/2 : ℝ)^unsignedBits N ≤ 1 := by
    rw [div_pow, one_pow, ← div_eq_mul_one_div]
    exact (div_le_one₀ hpow).mpr hN
  rw [pow_add, ← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1/2 : ℝ)^slack)

theorem dnfFairTrainingTape_capped_failure (n s r k : ℕ) (ε : ℚ) (slack : ℕ) :
    let cap := dnfFairTrainingCap n s r k ε slack
    (dnfFairTrainingLaw n s r k ε cap).expect
      (indicator (fun t => dnfFairTrainingSampler(n,s,r,k,ε,cap) t = none)) ≤ (1/2 : ℝ)^slack :=
  (dnfFairTrainingTape_failure_bound n s r k ε _).trans (fairTrainingCap_scale _ _)

/-- The accepted full training tape has the same law as in the original correctness theorem.
If a capped draw fails, the lower bound below charges that outcome as failure. -/
theorem dnfFairTraining_agnostic_probability {n s r k : ℕ} (hr : 0 < r) {ε : ℚ}
    (hε : 0 < (ε : ℝ)) (hε' : (ε : ℝ) < 1 / 2)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsSigned (realCast f)) (slack : ℕ) :
    let cap := dnfFairTrainingCap n s r k ε slack
    (2/3 : ℝ) * (1-(1/2 : ℝ)^slack) ≤
      (dnfFairTrainingLaw n s r k ε cap).expect (fun t =>
        (dnfFairTrainingSampler(n,s,r,k,ε,cap) t).elim 0 (indicator (fun z =>
          signedError (realCast f) (realCast (rationalDNFPredict n s r k ε f z)) ≤
            sInf (signedError (realCast f) '' boundedReadClass (n+1) s r k) + (ε : ℝ)))) := by
  let cap := dnfFairTrainingCap n s r k ε slack
  let h := dnfFairTrainingSuccess n s r k ε cap
  have hp := rationalDNF_agnostic_probability (s := s) (k := k) hr hε hε' f hf
  have hs := dnfFairTrainingSuccess_bound n s r k ε cap
  have he := hs.2.2.trans (fairTrainingCap_scale (dnfFairTrainingBiasedDraws n s r k ε) slack)
  have hh : 1 - (1/2 : ℝ)^slack ≤ h := by change 1 - h ≤ _ at he; linarith
  simp only [dnfFairTrainingTape_success_expect]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2/3)).trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp hs.1)

/-- Conditional on successful realization, every finite-tape statistic has
the expectation under the ideal DNF training law. -/
theorem dnfFairTrainingTape_conditional_expect (n s r k : ℕ) (ε : ℚ) {slack : ℕ} (hs : 0 < slack)
    (g : RationalDNFTrainingTape n s r k ε → ℝ) :
    let cap := dnfFairTrainingCap n s r k ε slack
    (dnfFairTrainingLaw n s r k ε cap).expect (fun t => (dnfFairTrainingSampler(n,s,r,k,ε,cap) t).elim 0 g) /
      (dnfFairTrainingLaw n s r k ε cap).expect (fun t =>
        (dnfFairTrainingSampler(n,s,r,k,ε,cap) t).elim 0 (fun _ => 1)) =
      (rationalDNFTrainingLaw n s r k ε).expect g := by
  let cap := dnfFairTrainingCap n s r k ε slack
  have hb := (dnfFairTrainingSuccess_bound n s r k ε cap).2.2.trans
    (fairTrainingCap_scale (dnfFairTrainingBiasedDraws n s r k ε) slack)
  have ht : (1/2 : ℝ)^slack < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hs.ne'
  have hp : 0 < dnfFairTrainingSuccess n s r k ε cap := by linarith
  simp only [dnfFairTrainingTape_success_expect, Law.expect_const, mul_one]
  exact mul_div_cancel_left₀ _ hp.ne'
end LeanPapers.LowRankCuts




