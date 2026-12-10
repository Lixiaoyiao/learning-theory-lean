import LeanPapers.LowRankCuts.FairDNFGraphTape

/-! Transport of finite-tape statistics through a capped fair-bit sampler. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

theorem fairTape_success_expect {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) (draw : X → Option Y) (c : ℝ)
    (h : ∀ y, p.expect (indicator (fun x => draw x = some y)) = c * q.mass y) (g : Y → ℝ) :
    p.expect (fun x => (draw x).elim 0 g) = c * q.expect g := by
  classical
  have hm (y : Y) : (p.map draw).mass (some y) = c * q.mass y := by
    rw [← h y]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : draw x = some y <;> simp [indicator, hx]
  have he := Law.expect_map p draw (fun out => out.elim 0 g)
  change p.expect ((fun out : Option Y => out.elim 0 g) ∘ draw) = _
  rw [← he]
  simp only [Law.expect, Fintype.sum_option, Option.elim, mul_zero, zero_add, hm, Finset.mul_sum, mul_assoc]

theorem fairTape_failure_mass {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) (draw : X → Option Y) (c : ℝ)
    (h : ∀ y, p.expect (indicator (fun x => draw x = some y)) = c * q.mass y) :
    p.expect (indicator (fun x => draw x = none)) = 1 - c := by
  classical
  have ht := fairTape_success_expect p q draw c h (fun _ => 1)
  rw [Law.expect_const, mul_one] at ht
  have hi (x : X) : indicator (fun x => draw x = none) x = 1 - (draw x).elim 0 (fun _ => 1) := by
    cases hx : draw x <;> simp [indicator, hx]
  rw [funext hi]
  simp only [Law.expect, mul_sub, Finset.sum_sub_distrib, mul_one, Law.sum_mass]
  congr 1

theorem fairBernoulli_successMass_bounds (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (m : ℕ) :
    1 - (1 / 2 : ℝ)^m ≤ fairRationalBernoulliSuccessMass q m ∧ fairRationalBernoulliSuccessMass q m ≤ 1 := by
  classical
  have he := fairRationalBernoulli_expect q hq hq' m (indicator (fun out => out = none))
  have hf := fairRationalBernoulli_fail q hq hq' m
  unfold indicator at hf
  simp only [indicator, Option.some_ne_none, if_false, if_true, mul_zero, add_zero, mul_one] at he
  rw [he] at hf
  refine ⟨?_,?_⟩
  · unfold fairRationalBernoulliSuccessMass
    linarith
  · have hnonneg := (fairBernoulliTapeLaw (unsignedBits q.den) m).expect_nonneg
      (indicator (fun words => fairRationalBernoulli q m words = none)) (fun z => by
        unfold indicator
        split <;> norm_num)
    unfold indicator at hnonneg
    rw [he] at hnonneg
    unfold fairRationalBernoulliSuccessMass
    linarith

theorem fair_one_sub_mul_le {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - a*b ≤ (1-a)+(1-b) := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem fair_one_sub_pow_le_mul {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (n : ℕ) :
    1 - b ^ n ≤ n * (1 - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    refine (fair_one_sub_mul_le (pow_le_one₀ hb₀ hb₁) hb₁).trans ?_
    linarith

theorem fairRationalGraph_failure_bound (n s r k : ℕ) (γ : ℚ) (m : ℕ) :
    let α := rationalCommonDNFNoise s r k γ
    let M := rationalCommonDNFGraphSamples n s r k γ
    (fairRationalGraphTapeLaw n s r k γ m).expect
      (indicator (fun t => fairGraphSamplePair (Fin n) α (α^2) M m t = none)) ≤
      2 * (M : ℝ) * (n : ℝ) * (1/2 : ℝ)^m := by
  let α := rationalCommonDNFNoise s r k γ
  let M := rationalCommonDNFGraphSamples n s r k γ
  let u := fairRationalBernoulliSuccessMass ((1 - α) / 2) m
  let v := fairRationalBernoulliSuccessMass ((1 - α^2) / 2) m
  have hp : (0 : ℝ) < α ∧ (α : ℝ) < 1 := by
    simpa only [α, rationalCommonDNFNoise, rationalDNFGraphNoise_cast] using
      ⟨(dnfGraphNoise_budget (rationalDNFDegree s r k γ)).1,
        (dnfGraphNoise_budget (rationalDNFDegree s r k γ)).2.1⟩
  have hα : 0 < α ∧ α < 1 := ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hα₂ : α^2 ≤ 1 := by nlinarith [mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)]
  have hu := fairBernoulli_successMass_bounds ((1 - α) / 2) (by linarith [hα.2])
    (by linarith [hα.1]) m
  have hv := fairBernoulli_successMass_bounds ((1 - α^2) / 2) (by linarith)
    (by nlinarith [sq_nonneg α]) m
  have hu₀ : 0 ≤ u :=
    (sub_nonneg.mpr (pow_le_one₀ (n := m) (by norm_num) (by norm_num))).trans hu.1
  have hv₀ : 0 ≤ v :=
    (sub_nonneg.mpr (pow_le_one₀ (n := m) (by norm_num) (by norm_num))).trans hv.1
  have h := fairTape_failure_mass (fairRationalGraphTapeLaw n s r k γ m) (rationalCommonDNFGraphLaw n s r k γ)
    (fairGraphSamplePair (Fin n) α (α^2) M m) ((u^n)^M * (v^n)^M) (fairRationalGraphSamples_expect n s r k γ m)
  change (fairRationalGraphTapeLaw n s r k γ m).expect
    (indicator (fun t => fairGraphSamplePair (Fin n) α (α^2) M m t = none)) ≤ _
  rw [h]
  have hU := fair_one_sub_pow_le_mul hu₀ hu.2 (n * M)
  have hV := fair_one_sub_pow_le_mul hv₀ hv.2 (n * M)
  rw [pow_mul] at hU hV
  have hprod := fair_one_sub_mul_le
    (pow_le_one₀ (n := M) (pow_nonneg hu₀ n) (pow_le_one₀ hu₀ hu.2))
    (pow_le_one₀ (n := M) (pow_nonneg hv₀ n) (pow_le_one₀ hv₀ hv.2))
  refine hprod.trans ((add_le_add hU hV).trans ?_)
  push_cast
  have h₁ : 1-u ≤ (1/2 : ℝ)^m := by unfold u; linarith [hu.1]
  have h₂ : 1-v ≤ (1/2 : ℝ)^m := by unfold v; linarith [hv.1]
  have hmul := add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n : ℝ) * (M : ℝ)))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (n : ℝ) * (M : ℝ)))
  convert hmul using 1
  ring

end LeanPapers.LowRankCuts


