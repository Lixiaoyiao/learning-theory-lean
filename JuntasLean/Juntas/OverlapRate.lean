import Juntas.HeightCaps
import Juntas.Threshold
import Juntas.QueryRates
import Juntas.IntersectionRisk
import Juntas.DistanceWindow

/-! The common population has size N = 2^(8u), while the number of
revealed columns grows at most as N^(3/4) times a polynomial in u. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {u k : ℕ} {δ ε : ℝ}

theorem revealed_size (hu : 4 ≤ u) (hk : k ≤ 8*u) :
    momentOrder u k * k ≤ 2*(8*u)^5 * dimension u := by
  rw [momentOrder]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (height_bounds hu hk).1) hk).trans_eq ?_
  ring

theorem revealed_fraction (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ k ≤ 8*u,
      ((momentOrder u k*k:ℕ):ℝ)/population u ≤ exp ((-1/4+ε)*sizeLog u) := by
  have ht := ((Subexp.constant 2).mul (((Subexp.constant 8).mul Subexp.index).pow 5))
    (4*ε) (by positivity)
  filter_upwards [ht,eventually_ge_atTop 4] with u he hu
  intro k hk
  have hp := population_pos u
  rw [add_mul,exp_add,show -1/4*sizeLog u = -(sizeLog u/4) by ring,← fraction,mul_comm ((dimension u:ℝ)/population u)]
  have hh := he.trans (exp_le_exp.mpr
    (show 4*ε*u ≤ ε*sizeLog u by linarith [mul_le_mul_of_nonneg_left (size_sandwich u).1 hε.le]))
  calc
    _ ≤ ((2*(8*u)^5:ℕ):ℝ) * dimension u / population u := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast revealed_size hu hk
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem overlap_exponent (h : Window δ k)
    (he : ((momentOrder u k*k:ℕ):ℝ)/population u ≤ exp ((-1/4+ε/2)*sizeLog u))
    (hε : 0 < ε) (hs : slack k ≤ 2*ε) :
    (((momentOrder u k*k:ℕ):ℝ)/population u)^minimum δ k ≤
      budget u k (-δ/4+ε) := by
  refine le_trans (pow_le_pow_left₀ (by positivity) he _) ?_
  rw [← exp_nat_mul,budget,scale,exp_le_exp,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sizeLog_nonneg u)
  have hm : (minimum δ k:ℝ) ≤ k := by exact_mod_cast h.fits
  linarith [minimum_lower δ k,mul_le_mul_of_nonneg_left hm hε.le,
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k:ℝ))]

variable {K : ℕ → ℕ} {Q : ℕ}

theorem overlap_rate (h : Regime K) (hd : Critical Q δ) :
    AtRate K (-δ/4) (fun u => overlapCost (population u) (K u)
      (momentOrder u (K u)*K u) (minimum δ (K u))) := by
  have hh : AtRate K (-δ/4) (fun u =>
      (((momentOrder u (K u)*K u:ℕ):ℝ)/population u)^minimum δ (K u)) := by
    intro ε hε
    filter_upwards [h.fits,h.grows.eventually hd.window,
      h.grows.eventually (shrink_eventually slack_tends (by positivity : 0 < 2*ε)),
      revealed_fraction (half_pos hε)] with u hk hw hs he
    rw [abs_of_nonneg (by positivity)]
    exact overlap_exponent hw (he _ hk) hε hs
  refine ((linear_power 2 (by decide)).zero_mul hh).le ?_ ?_
  · exact Eventually.of_forall (fun _ => by unfold overlapCost; positivity)
  exact Eventually.of_forall fun u => mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_two_pow (K u) (minimum δ (K u))) (by positivity)

end Juntas.Decoding
