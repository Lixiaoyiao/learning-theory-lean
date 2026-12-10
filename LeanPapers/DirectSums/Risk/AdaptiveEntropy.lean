import LeanPapers.DirectSums.Risk.Stopping
import LeanPapers.DirectSums.Risk.Insertion
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite exponential estimates for the adaptive-increment analysis. -/

open scoped BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace Law

variable {Ω : Type*} [Fintype Ω]

/-- Jensen's exponential inequality proved directly with the tangent bound. -/
theorem exp_expect_le (p : Law Ω) (f : Ω → ℝ) :
    Real.exp (p.expect f) ≤ p.expect (fun a => Real.exp (f a)) := by
  let μ := p.expect f
  have he := p.expect_mono (fun a => Real.add_one_le_exp (f a - μ))
  rw [expect_add, expect_sub, expect_const, expect_const] at he
  have h1 : 1 ≤ p.expect (fun a => Real.exp (f a - μ)) := by dsimp [μ] at he; linarith
  calc
    Real.exp μ = Real.exp μ * 1 := (mul_one _).symm
    _ ≤ Real.exp μ * p.expect (fun a => Real.exp (f a - μ)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = p.expect (fun a => Real.exp (f a)) := by
      rw [← expect_mul_left]
      apply congrArg p.expect
      funext a
      rw [← Real.exp_add]
      congr 1
      ring

/-- Conditional centering and bounded increments control a single step's exponential moment. -/
theorem exp_expect_step_le (p : Law Ω) (f : Ω → ℝ) (v θ : ℝ)
    (hmean : p.expect f = 0) (hvar : p.expect (fun a => f a ^ 2) ≤ v)
    (hbound : ∀ a, |θ * f a| ≤ 1) :
    p.expect (fun a => Real.exp (θ * f a)) ≤ Real.exp (θ ^ 2 * v) := by
  have hpoint (a : Ω) : Real.exp (θ * f a) ≤ 1 + θ * f a + θ ^ 2 * f a ^ 2 := by
    have he := (le_abs_self (Real.exp (θ * f a) - 1 - θ * f a)).trans
      (Real.abs_exp_sub_one_sub_id_le (hbound a))
    rw [mul_pow] at he
    linarith
  have he := p.expect_mono hpoint
  simp only [expect_add, expect_const, expect_mul_left, hmean, mul_zero, add_zero] at he
  have hv := mul_le_mul_of_nonneg_left hvar (sq_nonneg θ)
  exact he.trans ((add_le_add le_rfl hv).trans (by linarith [Real.add_one_le_exp (θ ^ 2 * v)]))

/-- A law-dependent selection of one of finitely many increment vectors costs the log of
their count when every fixed vector has a normalized exponential-moment bound. -/
theorem expected_adaptive_score_le {G : Type*} [Fintype G] [Nonempty G] (p : Law Ω)
    (selection : Ω → G) (score variance : G → Ω → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hmgf : ∀ g, p.expect (fun a => Real.exp (θ * score g a - θ ^ 2 * variance g a)) ≤ 1) :
    p.expect (fun a => score (selection a) a) ≤ Real.log (Fintype.card G : ℝ) / θ +
      θ * p.expect (fun a => variance (selection a) a) := by
  classical
  let f (g : G) (a : Ω) := θ * score g a - θ ^ 2 * variance g a
  have hpoint (a : Ω) : Real.exp (f (selection a) a) ≤ ∑ g, Real.exp (f g a) :=
    Finset.single_le_sum (f := fun g => Real.exp (f g a)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ _)
  have hm := p.expect_mono hpoint
  rw [expect_sum] at hm
  have hsum : ∑ g, p.expect (fun a => Real.exp (f g a)) ≤ (Fintype.card G : ℝ) := by
    calc
      _ ≤ ∑ _g : G, (1 : ℝ) := Finset.sum_le_sum fun g _ => hmgf g
      _ = _ := by simp [nsmul_eq_mul]
  have hE := (exp_expect_le p (fun a => f (selection a) a)).trans (hm.trans hsum)
  have hlog := Real.log_le_log (Real.exp_pos _) hE
  rw [Real.log_exp] at hlog
  simp only [f, expect_sub, expect_mul_left] at hlog
  calc
    _ ≤ (Real.log (Fintype.card G : ℝ) + θ ^ 2 * p.expect (fun a => variance (selection a) a)) / θ := by
      apply (le_div_iff₀ hθ).mpr
      nlinarith
    _ = Real.log (Fintype.card G : ℝ) / θ + ((θ * p.expect (fun a => variance (selection a) a)) * θ) / θ := by
      rw [add_div]
      ring
    _ = _ := by rw [mul_div_cancel_right₀ _ hθ.ne']

end Law

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- Center an arbitrary increment vector at the node's conditional label law. -/
def centeredIncrement (q : Law (Option Y)) (Δ : Y → ℝ) (a : Option Y) : ℝ :=
  a.elim 0 Δ - q.expect (fun b => b.elim 0 Δ)

/-- The conditional variance is bounded by the largest ordinary-label probability times
the square norm of the increment. The neutral outcome contributes zero before centering. -/
theorem centeredIncrement_sq_le (q : Law (Option Y)) (Δ : Y → ℝ) :
    q.expect (fun a => centeredIncrement q Δ a ^ 2) ≤ maxLabelMass q * ∑ y, Δ y ^ 2 := by
  let f (a : Option Y) := a.elim 0 Δ
  let μ := q.expect f
  have hsq : (fun a => centeredIncrement q Δ a ^ 2) = (fun a => f a ^ 2 - (2 * μ) * f a + μ ^ 2) := by
    funext a
    unfold centeredIncrement f μ
    ring
  rw [hsq, Law.expect_add, Law.expect_sub, Law.expect_mul_left, Law.expect_const]
  change q.expect (fun a => f a ^ 2) - (2 * μ) * μ + μ ^ 2 ≤ _
  have hM : q.expect (fun a => f a ^ 2) ≤ maxLabelMass q * ∑ y, Δ y ^ 2 := by
    rw [Law.expect, Fintype.sum_option, Finset.mul_sum]
    simp only [f, Option.elim_none, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add, Option.elim_some]
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_right (mass_le_maxLabelMass q y) (sq_nonneg _)
  nlinarith [sq_nonneg μ]

/-- A single centered score increment satisfies the stepwise bound used by the
exponential-martingale argument. -/
theorem centeredIncrement_mgf_le (q : Law (Option Y)) (Δ : Y → ℝ) (θ : ℝ)
    (hθ : |θ| ≤ 1 / 2) (hΔ : ∀ y, |Δ y| ≤ 1) :
    q.expect (fun a => Real.exp (θ * centeredIncrement q Δ a)) ≤
      Real.exp (θ ^ 2 * (maxLabelMass q * ∑ y, Δ y ^ 2)) := by
  refine Law.exp_expect_step_le q (centeredIncrement q Δ) _ θ ?_ (centeredIncrement_sq_le q Δ) ?_
  · unfold centeredIncrement
    rw [Law.expect_sub, Law.expect_const, sub_self]
  · intro a
    let f (b : Option Y) := b.elim 0 Δ
    have hf (b : Option Y) : |f b| ≤ 1 := by cases b <;> simp [f, hΔ]
    have hμ : |q.expect f| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · have he := q.expect_mono (fun b => (abs_le.mp (hf b)).1)
        rwa [Law.expect_const] at he
      · exact q.expect_le_one _ (fun b => (abs_le.mp (hf b)).2)
    have h := (abs_sub (f a) (q.expect f)).trans (add_le_add (hf a) hμ)
    change |θ * (f a - q.expect f)| ≤ 1
    rw [abs_mul]
    calc
      _ ≤ (1 / 2 : ℝ) * (1 + 1) := mul_le_mul hθ h (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num

end LeanPapers.DirectSums.Risk
