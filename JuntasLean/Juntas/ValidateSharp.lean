import Juntas.Advantage
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Validation with enough slack for truncation and a timeout. -/
noncomputable section
open Real
namespace Juntas

theorem exp_test_small {x : ℝ} (hx : x ≤ -12) : exp x ≤ 1/4096 := by
  have he : (4096:ℝ) ≤ exp 12 := by
    have hh := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 12
    rw [← exp_nat_mul] at hh
    norm_num at hh
    exact hh
  refine le_trans (exp_le_exp.mpr hx) ?_
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

variable {X H Ω : Type} [Fintype X] [Fintype H] [Fintype Ω] [Nonempty X]
    {m : ℕ} (ν : Law Ω) (eval : H → X → Ω → Bool) (A : Learner X H m)

theorem sharp_gap (μ : Law (Example X)) (h : 2/3-1/20 ≤ success ν eval A μ (1/4)) :
    3/5 ≤ validation ν eval A μ 400 - validation ν eval A (Law.uniform _) 400 := by
  have hh := validation_lb ν eval A μ (by decide : 0 < 400) (by norm_num : (0:ℝ) < 1/8)
  rw [show (3:ℝ)/8-1/8 = 1/4 by norm_num] at hh
  have h₁ : (2/3 - 1/20 : ℝ) * (1-1/4096) ≤ validation ν eval A μ 400 := by
    refine le_trans (mul_le_mul h ?_ (by norm_num) (by linarith)) hh
    exact sub_le_sub_left (exp_test_small (by norm_num)) _
  have h₂ := (validation_null ν eval A (by decide : 0 < 400)).trans (exp_test_small (by norm_num))
  linarith only [h₁,h₂]

theorem after_simulation {Y : Type} [Fintype Y] [Nonempty Y]
    (K : Y → Law (Example X)) (hn : (Law.uniform _).bind K = Law.uniform _)
    (P : Law Y) (μ : Law (Example X)) {δ : ℝ}
    (hp : Close δ (P.bind K) μ)
    (h : 2/3-1/20 ≤ success ν eval A μ (1/4)) :
    3/5 - ((m+400:ℕ):ℝ) * δ ≤
      (P.iid (m+400)).mean (sourceTest ν eval A K 400) -
      ((Law.uniform _).iid (m+400)).mean (sourceTest ν eval A K 400) := by
  have he := (hp.iid (m+400)) _ (validator_test ν eval A 400)
  rw [validator_mean,validator_mean,abs_le] at he
  rw [source_mean,source_mean,hn]
  linarith only [he.1,sharp_gap ν eval A μ h]

end Juntas
