import Juntas.OverlapRate
import Juntas.QuarterCore
import Juntas.TwentySeven
import Juntas.AdaptiveLower

/-! The inverse probability of one test grows at the smaller of the
two exponents. This is where the factor 1/4 enters the lower bound. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {Q u k : ℕ} {τ δ ε : ℝ}

def theta (τ δ : ℝ) := min τ (δ/4)
def positiveCost (Q : ℕ) (τ δ : ℝ) (u k : ℕ) :=
  perQuery Q (population u) k (threshold Q τ u k) (momentOrder u k) (minimum δ k)

def lowerError (Q : ℕ) (τ δ ε : ℝ) (u k : ℕ) := risk27 Q δ k +
  (exp (-(u:ℝ)) + (2*budget u k (theta τ δ-ε)*positiveCost Q τ δ u k + exp (-(u:ℝ))))

theorem inv_power (hQ : 2 ≤ Q) (hτ : 0 ≤ τ) (u k : ℕ) :
    1/(Q:ℝ)^threshold Q τ u k ≤ budget u k (-τ) := by
  have he := (power_threshold hQ hτ u k).1
  rw [show budget u k (-τ) = 1/budget u k τ by rw [budget,neg_mul,exp_neg,one_div,budget]]
  exact one_div_le_one_div_of_le (exp_pos _) he

theorem SizeOK.single_guess (h : SizeOK Q τ u k) :
    1/((population u).choose k:ℝ) ≤ exp (-(u:ℝ)) := by
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  have hp := population_pos u
  have hh' := choose_population (by have := h.large; omega) (by have := h.high; omega) h.bound
  refine le_trans (b := (population u:ℝ)) ?_ (by exact_mod_cast hh')
  rw [← le_log_iff_exp_le (by positivity)]
  have hh : 4*(u:ℝ) ≤ log (population u) := (size_sandwich u).1
  linarith [Nat.cast_nonneg (α := ℝ) u]

theorem SizeOK.compare_lower (h : SizeOK Q τ u k) {q : ℕ}
    (hq : (q:ℝ) ≤ budget u k (theta τ δ-ε)) :
    risk27 Q δ k + lowerCost Q (population u) (height u k) (k/2) k (threshold Q τ u k)
      q (minimum δ k) (momentOrder u k) ≤ lowerError Q τ δ ε u k := by
  unfold lowerError lowerCost positiveCost
  refine add_le_add le_rfl (add_le_add h.risk_small (add_le_add ?_ h.single_guess))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num))
    (by unfold perQuery overlapCost; positivity)

variable {K : ℕ → ℕ}

theorem positive_rate (h : Regime K) (hQ : 2 ≤ Q)
    (hτ : 0 < τ) (hd : Critical Q δ) :
    AtRate K (-(theta τ δ)) (fun u => positiveCost Q τ δ u (K u)) := by
  have he : AtRate K (-τ) (fun u => 1/(Q:ℝ)^threshold Q τ u (K u)) :=
    AtRate.of_bound (Eventually.of_forall fun u => by
      rw [abs_of_nonneg (by positivity)]; exact inv_power hQ hτ.le _ _)
  have h₁ := he.weaken (neg_le_neg (min_le_left τ (δ/4)))
  have h₂ := (overlap_rate h hd).weaken
    (show -δ/4 ≤ -min τ (δ/4) by rw [neg_div]; exact neg_le_neg (min_le_right _ _))
  exact h₁.add h₂ h

theorem error_lower_tends (h : Regime K) (hQ : 2 ≤ Q)
    (hτ : 0 < τ) (hd : Critical Q δ) (hε : 0 < ε) :
    Tendsto (fun u => lowerError Q τ δ ε u (K u)) atTop (𝓝 0) := by
  have hh := ((h.constant 2).zero_mul (rate_exact (theta τ δ - ε))).squeeze
    h (positive_rate h hQ hτ hd) (by linarith)
  have he := (exp_decay (by norm_num : (0:ℝ) < 1)).tendsto
  simp only [one_mul] at he
  simpa only [Function.comp_apply,lowerError,zero_add] using
    ((risk27_tends hQ hd).comp h.grows).add (he.add (hh.add he))

end Juntas.Decoding
