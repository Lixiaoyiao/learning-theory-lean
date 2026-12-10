import LeanPapers.LowRankCuts.FairBernoulliSampler
import LeanPapers.LowRankCuts.RationalDNFTrials

/-! Conditional sampling laws for the rational bit draws used by the DNF learner. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

noncomputable def fairRationalBernoulliSuccessMass (q : ℚ) (m : ℕ) : ℝ :=
  1 - (1 - (q.den : ℝ) / 2 ^ unsignedBits q.den) ^ m

theorem fairRationalBernoulli_bit_mass (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (m : ℕ) (b : Bool) :
    (fairBernoulliTapeLaw (unsignedBits q.den) m).expect
      (indicator (fun tape => fairRationalBernoulli q m tape = some b)) =
      fairRationalBernoulliSuccessMass q m *
        (dnfCenterLaw (q : ℝ) (by exact_mod_cast hq) (by exact_mod_cast hq')).mass b := by
  classical
  have h := fairRationalBernoulli_expect q hq hq' m (indicator (fun out => out = some b))
  cases b <;> simpa [indicator, fairRationalBernoulliSuccessMass, dnfCenterLaw] using h

abbrev FairCenterTape (I : Type*) (q : ℚ) (m : ℕ) :=
  I → Samples (BinaryWord (unsignedBits q.den)) m

def fairCenterBits {I : Type*} (q : ℚ) (m : ℕ) (tape : FairCenterTape I q m) (i : I) : Option Bool :=
  fairRationalBernoulli q m (tape i)

noncomputable def fairCenterTapeLaw {I : Type*} [Fintype I] [DecidableEq I] (q : ℚ) (m : ℕ) :
    Law (FairCenterTape I q m) :=
  Law.pi (fun _ => fairBernoulliTapeLaw (unsignedBits q.den) m)

private theorem indicator_forall_product {I : Type*} [Fintype I] (p : I → Prop) :
    indicator (fun _ : Unit => ∀ i, p i) () = ∏ i, indicator (fun _ : Unit => p i) () := by
  classical
  by_cases h : ∀ i, p i
  · simp [indicator, h]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    have hz : indicator (fun _ : Unit => p i) () = 0 := by simp [indicator, hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    simp [indicator, h]

/-- Each successful vector has the exact independent Bernoulli mass, scaled by
the probability that every coordinate was accepted. -/
theorem fairCenterBits_mass {I : Type*} [Fintype I] [DecidableEq I]
    (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (m : ℕ) (b : I → Bool) :
    (fairCenterTapeLaw q m).expect (indicator (fun tape => ∀ i, fairCenterBits q m tape i = some (b i))) =
      fairRationalBernoulliSuccessMass q m ^ Fintype.card I *
        (Law.pi (fun _ : I => dnfCenterLaw (q : ℝ) (by exact_mod_cast hq) (by exact_mod_cast hq'))).mass b := by
  classical
  have he (tape : FairCenterTape I q m) :
      indicator (fun t => ∀ i, fairCenterBits q m t i = some (b i)) tape =
      ∏ i, indicator (fun t => fairRationalBernoulli q m t = some (b i)) (tape i) := by
    simpa only [indicator, fairCenterBits] using
      indicator_forall_product (fun i => fairRationalBernoulli q m (tape i) = some (b i))
  rw [funext he, fairCenterTapeLaw, Law.expect_pi]
  simp_rw [fairRationalBernoulli_bit_mass q hq hq' m]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rfl

theorem dnfCenterBits_from_fair_bits {I : Type*} [Fintype I] [DecidableEq I]
    (s r k : ℕ) (γ : ℚ) (m : ℕ) (b : I → Bool) :
    let q := rationalDNFCenterRate s r k γ
    let hq := rationalDNFCenterRate_budgets s r k γ
    (fairCenterTapeLaw q m).expect (indicator (fun tape => ∀ i, fairCenterBits q m tape i = some (b i))) =
      fairRationalBernoulliSuccessMass q m ^ Fintype.card I *
        (Law.pi (fun _ : I => dnfCenterLaw (q : ℝ) hq.1.le hq.2.1)).mass b := by
  dsimp only
  exact fairCenterBits_mass _ (by exact_mod_cast (rationalDNFCenterRate_budgets s r k γ).1.le)
    (by exact_mod_cast (rationalDNFCenterRate_budgets s r k γ).2.1) m b

/-- A fair coordinate and a rational flip implement one noise pair. -/
def fairNoisyPair (α : ℚ) (m : ℕ)
    (tape : Bool × Samples (BinaryWord (unsignedBits ((1 - α) / 2 : ℚ).den)) m) :
    Option (Bool × Bool) :=
  (fairRationalBernoulli ((1 - α) / 2) m tape.2).map (fun flip =>
    (tape.1, if flip then !tape.1 else tape.1))

theorem fairNoisyPair_mass (α : ℚ) (hα : -1 ≤ α) (hα' : α ≤ 1) (m : ℕ) (b : Bool × Bool) :
    let q : ℚ := (1 - α) / 2
    ((trialUniformLaw Bool).prod (fairBernoulliTapeLaw (unsignedBits q.den) m)).expect
      (indicator (fun tape => fairNoisyPair α m tape = some b)) =
      fairRationalBernoulliSuccessMass q m * noiseBitMass (α : ℝ) b := by
  classical
  let q : ℚ := (1 - α) / 2
  let μ := fairBernoulliTapeLaw (unsignedBits q.den) m
  have hq : 0 ≤ q := by unfold q; linarith
  have hq' : q ≤ 1 := by unfold q; linarith
  rcases b with ⟨b₁,b₂⟩
  have hx (a : Bool) :
      μ.expect (fun t => indicator (fun tape => fairNoisyPair α m tape = some (b₁, b₂)) (a,t)) =
        (if a = b₁ then fairRationalBernoulliSuccessMass q m *
          (if b₁ ≠ b₂ then (q : ℝ) else 1 - (q : ℝ)) else 0) := by
    have h := fairRationalBernoulli_expect q hq hq' m (indicator (fun out =>
      out.map (fun flip => (a, if flip then !a else a)) = some (b₁,b₂)))
    cases a <;> cases b₁ <;> cases b₂ <;>
      simp [μ, fairNoisyPair, indicator, fairRationalBernoulliSuccessMass, q] at h ⊢ <;> exact h
  change ((trialUniformLaw Bool).prod μ).expect
    (indicator (fun tape => fairNoisyPair α m tape = some (b₁,b₂))) =
      fairRationalBernoulliSuccessMass q m * noiseBitMass (α : ℝ) (b₁,b₂)
  rw [lawExpect_prod_iterated, funext hx]
  cases b₁ <;> cases b₂ <;>
    simp [Law.expect, trialUniformLaw, noiseBitMass, bitValue, q] <;> ring

end LeanPapers.LowRankCuts



