import LeanPapers.DirectSums.Risk.AdaptiveEntropy
import LeanPapers.DirectSums.Risk.SequentialGame

/-! Conditional iteration and adaptive entropy for the finite sequential game. -/

open scoped BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk.SequentialGame

universe u

instance pathFintype : (g : SequentialGame.{u}) → Fintype g.Path
  | .terminal _ => inferInstanceAs (Fintype PUnit)
  | @stage Y _ _ next => by
    letI : ∀ a, Fintype (next a).Path := fun a => pathFintype (next a)
    exact inferInstanceAs (Fintype (Σ a : Option Y, (next a).Path))

/-- The law of the path drawn by a tree of conditional label laws. -/
def pathLaw : (g : SequentialGame.{u}) → g.Adversary → Law g.Path
  | .terminal _, _ => Law.point PUnit.unit
  | @stage Y _ _ next, q =>
    { mass := fun a => q.1.mass a.1 * (pathLaw (next a.1) (q.2 a.1)).mass a.2
      mass_nonneg := fun a => mul_nonneg (q.1.mass_nonneg a.1) (Law.mass_nonneg _ _)
      sum_mass := by
        change (∑ a : Σ b : Option Y, (next b).Path, q.1.mass a.1 * (pathLaw (next a.1) (q.2 a.1)).mass a.2) = 1
        rw [Fintype.sum_sigma]
        simp only [← Finset.mul_sum]
        calc
          _ = ∑ a : Option Y, q.1.mass a := by
            apply Finset.sum_congr rfl
            intro a _
            have h := (pathLaw (next a) (q.2 a)).sum_mass
            simpa only [mul_one] using congrArg (fun v => q.1.mass a * v) h
          _ = 1 := q.1.sum_mass }

private theorem expect_pathLaw_stage {Y : Type u} [Fintype Y] [Nonempty Y]
    (next : Option Y → SequentialGame.{u}) (q : (SequentialGame.stage Y next).Adversary)
    (f : (SequentialGame.stage Y next).Path → ℝ) :
    (pathLaw (.stage Y next) q).expect f =
      q.1.expect (fun a => (pathLaw (next a) (q.2 a)).expect (fun rest => f ⟨a, rest⟩)) := by
  change (∑ a : Σ b : Option Y, (next b).Path,
      (q.1.mass a.1 * (pathLaw (next a.1) (q.2 a.1)).mass a.2) * f a) = _
  rw [Fintype.sum_sigma]
  simp only [Law.expect, Finset.mul_sum, mul_assoc]

def terminalScore : (g : SequentialGame.{u}) → g.Path → ℝ
  | .terminal v, _ => v
  | @stage _ _ _ next, a => terminalScore (next a.1) a.2

def pathBaseline : (g : SequentialGame.{u}) → g.Adversary → g.Path → ℝ
  | .terminal _, _, _ => 0
  | @stage _ _ _ next, q, a => maxLabelMass q.1 + pathBaseline (next a.1) (q.2 a.1) a.2

/-- The backward dual value equals expected terminal payoff minus the adversary baseline. -/
theorem dualValue_eq_path_expect (g : SequentialGame.{u}) (q : g.Adversary) :
    g.dualValue q = (g.pathLaw q).expect (fun a => g.terminalScore a - g.pathBaseline q a) := by
  induction g with
  | terminal v => simp [dualValue, pathLaw, terminalScore, pathBaseline]
  | @stage Y _ _ next ih =>
    rw [expect_pathLaw_stage, dualValue, stageDualScore]
    simp_rw [ih]
    rw [← Law.expect_const q.1 (maxLabelMass q.1), ← Law.expect_sub]
    apply congrArg q.1.expect
    funext a
    rw [← Law.expect_const (pathLaw (next a) (q.2 a)) (maxLabelMass q.1), ← Law.expect_sub]
    apply congrArg (pathLaw (next a) (q.2 a)).expect
    funext rest
    simp only [terminalScore, pathBaseline]
    ring

/-- A fixed vector of ordinary-label increments at each history. -/
def IncrementTree : SequentialGame.{u} → Type u
  | .terminal _ => PUnit
  | @stage Y _ _ next => (Y → ℝ) × ((a : Option Y) → IncrementTree (next a))

def incrementsBounded : (g : SequentialGame.{u}) → g.IncrementTree → Prop
  | .terminal _, _ => True
  | @stage _ _ _ next, Δ => (∀ y, |Δ.1 y| ≤ 1) ∧ ∀ a, incrementsBounded (next a) (Δ.2 a)

def incrementScore : (g : SequentialGame.{u}) → g.Adversary → g.IncrementTree → g.Path → ℝ
  | .terminal _, _, _, _ => 0
  | @stage _ _ _ next, q, Δ, a =>
    centeredIncrement q.1 Δ.1 a.1 + incrementScore (next a.1) (q.2 a.1) (Δ.2 a.1) a.2

def incrementVariance : (g : SequentialGame.{u}) → g.Adversary → g.IncrementTree → g.Path → ℝ
  | .terminal _, _, _, _ => 0
  | @stage _ _ _ next, q, Δ, a =>
    maxLabelMass q.1 * (∑ y, Δ.1 y ^ 2) + incrementVariance (next a.1) (q.2 a.1) (Δ.2 a.1) a.2

theorem expect_incrementScore_eq_zero (g : SequentialGame.{u}) (q : g.Adversary) (Δ : g.IncrementTree) :
    (g.pathLaw q).expect (g.incrementScore q Δ) = 0 := by
  induction g with
  | terminal _ => simp [incrementScore, pathLaw]
  | @stage Y _ _ next ih =>
    rw [expect_pathLaw_stage]
    have hinner (a : Option Y) : (pathLaw (next a) (q.2 a)).expect
        (fun rest => (SequentialGame.stage Y next).incrementScore q Δ ⟨a, rest⟩) = centeredIncrement q.1 Δ.1 a := by
      simp only [incrementScore, Law.expect_add, Law.expect_const]
      rw [show (pathLaw (next a) (q.2 a)).expect (fun rest => (next a).incrementScore (q.2 a) (Δ.2 a) rest) = 0 from
        ih a (q.2 a) (Δ.2 a), add_zero]
    simp only [hinner]
    unfold centeredIncrement
    rw [Law.expect_sub, Law.expect_const, sub_self]

/-- Conditional iteration gives the normalized exponential moment for a fixed bounded
increment along the entire finite adversary path. -/
theorem incrementTree_mgf (g : SequentialGame.{u}) (q : g.Adversary) (Δ : g.IncrementTree)
    (hΔ : g.incrementsBounded Δ) (θ : ℝ) (hθ : |θ| ≤ 1 / 2) :
    (g.pathLaw q).expect (fun a => Real.exp (θ * g.incrementScore q Δ a - θ ^ 2 * g.incrementVariance q Δ a)) ≤ 1 := by
  induction g with
  | terminal v => simp [incrementScore, incrementVariance]
  | @stage Y _ _ next ih =>
    let f (a : Option Y) := Real.exp (θ * centeredIncrement q.1 Δ.1 a - θ ^ 2 * (maxLabelMass q.1 * ∑ y, Δ.1 y ^ 2))
    let F (a : Option Y) (rest : (next a).Path) := Real.exp
      (θ * (next a).incrementScore (q.2 a) (Δ.2 a) rest - θ ^ 2 * (next a).incrementVariance (q.2 a) (Δ.2 a) rest)
    rw [expect_pathLaw_stage]
    have hsplit (a : Option Y) (rest : (next a).Path) :
        Real.exp (θ * (SequentialGame.stage Y next).incrementScore q Δ ⟨a, rest⟩ -
          θ ^ 2 * (SequentialGame.stage Y next).incrementVariance q Δ ⟨a, rest⟩) = f a * F a rest := by
      simp only [f, F, incrementScore, incrementVariance]
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hsplit, Law.expect_mul_left]
    have hm := q.1.expect_mono (fun a => mul_le_mul_of_nonneg_left (ih a (q.2 a) (Δ.2 a) (hΔ.2 a))
      (show 0 ≤ f a from (Real.exp_pos _).le))
    simp only [mul_one] at hm
    apply hm.trans
    let v := maxLabelMass q.1 * (∑ y, Δ.1 y ^ 2)
    have hs := centeredIncrement_mgf_le q.1 Δ.1 θ hθ hΔ.1
    have hq : q.1.expect f = (Real.exp (θ ^ 2 * v))⁻¹ * q.1.expect (fun a => Real.exp (θ * centeredIncrement q.1 Δ.1 a)) := by
      rw [← Law.expect_mul_left]
      apply congrArg q.1.expect
      funext a
      unfold f
      rw [Real.exp_sub, div_eq_mul_inv]
      exact mul_comm _ _
    rw [hq, ← inv_mul_cancel₀ (Real.exp_pos (θ ^ 2 * v)).ne']
    exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- Appendix B's finite counting estimate for a vector chosen using the observed path. -/
theorem expected_selected_increment_le {G : Type*} [Fintype G] [Nonempty G]
    (g : SequentialGame.{u}) (q : g.Adversary) (Δ : G → g.IncrementTree)
    (hΔ : ∀ j, g.incrementsBounded (Δ j)) (selected : g.Path → G)
    {θ : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1 / 2) :
    (g.pathLaw q).expect (fun a => g.incrementScore q (Δ (selected a)) a) ≤
      Real.log (Fintype.card G : ℝ) / θ + θ * (g.pathLaw q).expect (fun a => g.incrementVariance q (Δ (selected a)) a) := by
  exact Law.expected_adaptive_score_le (g.pathLaw q) selected (fun j => g.incrementScore q (Δ j))
    (fun j => g.incrementVariance q (Δ j)) hθ (fun j => g.incrementTree_mgf q (Δ j) (hΔ j) θ (by rwa [abs_of_pos hθ]))

private theorem optimize_entropy_variance {score entropy variance : ℝ} (hE : 0 < entropy) (hV : 0 < variance)
    (h : ∀ θ, 0 < θ → θ ≤ 1 / 2 → score ≤ entropy / θ + θ * variance) :
    score ≤ 2 * Real.sqrt (entropy * variance) + 4 * entropy := by
  let θ := Real.sqrt (entropy / variance)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (div_pos hE hV)
  have hsq : θ ^ 2 = entropy / variance := Real.sq_sqrt (div_nonneg hE.le hV.le)
  have hm : θ ^ 2 * variance = entropy := (eq_div_iff hV.ne').mp hsq
  by_cases hsmall : θ ≤ 1 / 2
  · have hdiv : entropy / θ = θ * variance := by
      apply (div_eq_iff hθ.ne').mpr
      nlinarith only [hm]
    have hprod : θ * variance = Real.sqrt (entropy * variance) := by
      calc
        _ = Real.sqrt (entropy / variance) * Real.sqrt (variance ^ 2) := by rw [Real.sqrt_sq hV.le]
        _ = _ := by
          rw [← Real.sqrt_mul (div_nonneg hE.le hV.le)]
          congr 1
          field_simp
    have hle := h θ hθ hsmall
    rw [hdiv, hprod] at hle
    linarith
  · have ht : (1 / 2 : ℝ) ≤ θ := (lt_of_not_ge hsmall).le
    have hb : (1 / 2 : ℝ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by norm_num) ht _
    have hB := mul_le_mul_of_nonneg_right hb hV.le
    rw [hm] at hB
    have hle := h (1 / 2) (by norm_num) le_rfl
    linarith [Real.sqrt_nonneg (entropy * variance)]

/-- Optimized entropy-variance bound at one adaptive layer. -/
theorem expected_selected_increment_optimized_le {G : Type*} [Fintype G] [Nonempty G]
    (g : SequentialGame.{u}) (q : g.Adversary) (Δ : G → g.IncrementTree)
    (hΔ : ∀ j, g.incrementsBounded (Δ j)) (selected : g.Path → G)
    {entropy variance : ℝ} (hE : 0 < entropy) (hV : 0 < variance)
    (hcount : Real.log (Fintype.card G : ℝ) ≤ entropy)
    (hvar : (g.pathLaw q).expect (fun a => g.incrementVariance q (Δ (selected a)) a) ≤ variance) :
    (g.pathLaw q).expect (fun a => g.incrementScore q (Δ (selected a)) a) ≤
      2 * Real.sqrt (entropy * variance) + 4 * entropy := by
  apply optimize_entropy_variance hE hV
  intro θ hθ hθmax
  exact (g.expected_selected_increment_le q Δ hΔ selected hθ hθmax).trans
    (add_le_add (div_le_div_of_nonneg_right hcount hθ.le) (mul_le_mul_of_nonneg_left hvar hθ.le))

/-- Use a finite family of increments at each layer to upper-bound the actual game value.
The pathwise decomposition carries any residual and comparator penalty in `residual`. -/
theorem value_le_selected_layers {I : Type*} [Fintype I] {G : I → Type*}
    [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    (g : SequentialGame.{u}) (q : g.Adversary) (hdual : g.dualValue q = g.value)
    (start : g.IncrementTree) (Δ : ∀ i, G i → g.IncrementTree)
    (hΔ : ∀ i j, g.incrementsBounded (Δ i j)) (selected : ∀ i, g.Path → G i)
    (θ : I → ℝ) (hθ : ∀ i, 0 < θ i) (hθmax : ∀ i, θ i ≤ 1 / 2)
    (residual : g.Path → ℝ)
    (hdecomp : ∀ a, g.terminalScore a - g.pathBaseline q a ≤
      residual a + g.incrementScore q start a + ∑ i, g.incrementScore q (Δ i (selected i a)) a) :
    g.value ≤ (g.pathLaw q).expect residual +
      ∑ i, (Real.log (Fintype.card (G i) : ℝ) / θ i +
        θ i * (g.pathLaw q).expect (fun a => g.incrementVariance q (Δ i (selected i a)) a)) := by
  rw [← hdual, dualValue_eq_path_expect]
  have he := (g.pathLaw q).expect_mono hdecomp
  simp only [Law.expect_add, Law.expect_sum, expect_incrementScore_eq_zero, add_zero] at he
  exact he.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ =>
    g.expected_selected_increment_le q (Δ i) (hΔ i) (selected i) (hθ i) (hθmax i))))

/-- Forward-game value bound in terms of entropy, predictable variance and residual at
the stopping layers, with the exponential parameter optimized independently per layer. -/
theorem value_le_optimized_layers {I : Type*} [Fintype I] {G : I → Type*}
    [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    (g : SequentialGame.{u}) (q : g.Adversary) (hdual : g.dualValue q = g.value)
    (start : g.IncrementTree) (Δ : ∀ i, G i → g.IncrementTree)
    (hΔ : ∀ i j, g.incrementsBounded (Δ i j)) (selected : ∀ i, g.Path → G i)
    (entropy variance : I → ℝ) (hE : ∀ i, 0 < entropy i) (hV : ∀ i, 0 < variance i)
    (hcount : ∀ i, Real.log (Fintype.card (G i) : ℝ) ≤ entropy i)
    (hvar : ∀ i, (g.pathLaw q).expect (fun a => g.incrementVariance q (Δ i (selected i a)) a) ≤ variance i)
    (residual : g.Path → ℝ)
    (hdecomp : ∀ a, g.terminalScore a - g.pathBaseline q a ≤
      residual a + g.incrementScore q start a + ∑ i, g.incrementScore q (Δ i (selected i a)) a) :
    g.value ≤ (g.pathLaw q).expect residual + ∑ i, (2 * Real.sqrt (entropy i * variance i) + 4 * entropy i) := by
  rw [← hdual, dualValue_eq_path_expect]
  have he := (g.pathLaw q).expect_mono hdecomp
  simp only [Law.expect_add, Law.expect_sum, expect_incrementScore_eq_zero, add_zero] at he
  exact he.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ =>
    g.expected_selected_increment_optimized_le q (Δ i) (hΔ i) (selected i) (hE i) (hV i) (hcount i) (hvar i))))

/-- The paper's inverse-weight penalty absorbs the remaining square-root dependence on
the weighted number of comparator hits. -/
theorem regret_absorb_weight_moment {value scale C M : ℝ} (hs : 0 ≤ scale) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hvalue : value ≤ C * scale * Real.sqrt (1 + M) - scale * M) :
    value ≤ scale * (C + C ^ 2 / 4) := by
  have hsqrt : Real.sqrt (1 + M) ≤ 1 + Real.sqrt M := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sqrt_nonneg M, Real.sq_sqrt hM]⟩
  have hb := mul_le_mul_of_nonneg_left hsqrt hC
  have hbound : C * Real.sqrt (1 + M) - M ≤ C + C ^ 2 / 4 := by
    nlinarith [sq_nonneg (Real.sqrt M - C / 2), Real.sq_sqrt hM]
  refine hvalue.trans ?_
  have hscaled := mul_le_mul_of_nonneg_left hbound hs
  nlinarith

end LeanPapers.DirectSums.Risk.SequentialGame
