import Juntas.UpperBudgets

/-! The number of trials balances the loss N^(-w/4). A constant
factor on each draw is enough; we need no approximation of a product
of many hypergeometric ratios. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.Decoding
variable {Q u k w : ℕ} {τ δ : ℝ}

theorem SizeOK.trial_space (h : SizeOK Q τ u k) (hw : w ≤ k) :
    w ≤ trialSize Q τ u k ∧
    exp (-(sizeLog u/4) - log 2) ≤
      (((trialSize Q τ u k+1-w:ℕ):ℝ)/population u) := by
  have hh := h.geometry.2.2.2.2
  have hd := dimension_pos u
  refine ⟨by omega,?_⟩
  rw [exp_sub,← fraction,exp_log (by norm_num),div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show dimension u ≤ (trialSize Q τ u k+1-w)*2 by omega)

theorem SizeOK.many_hits (h : SizeOK Q τ u k) (hw : Window δ k)
    (hm : 8 ≤ width k) :
    (k:ℝ) ≤ trialCount δ u k *
      hitFloor (population u) (trialSize Q τ u k) (weightAt δ k) := by
  let w := weightAt δ k
  have hwk : w ≤ k := hw.weight_range.2.le
  have he := pow_le_pow_left₀ (exp_pos _).le (h.trial_space hwk).2 w
  have ht : budget u k (δ/4+slack k) ≤ trialCount δ u k := Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul ht he (by positivity) (by positivity))
  rw [budget,← exp_nat_mul,← exp_add,scale]
  refine le_trans (b := exp k) (by linarith [add_one_le_exp (k:ℝ)]) (exp_le_exp.mpr ?_)
  have hn : (k:ℝ)/2 ≤ sizeLog u := by
    linarith [(size_sandwich u).1,show (k:ℝ) ≤ 8*u by exact_mod_cast h.bound]
  have hh : 4*(k:ℝ) ≤ (k:ℝ)*slack k*sizeLog u := by
    rw [scale_width hw.pos]
    linarith [mul_le_mul hm hn (by positivity) (by unfold width; positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hw.weight_le (sizeLog_nonneg u)
  have h₂ : w * log 2 ≤ (k:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      (Nat.cast_nonneg (α := ℝ) w)) ?_
    rw [mul_one]
    exact_mod_cast hwk
  unfold w at *
  linarith only [h₁,h₂,hh,Nat.cast_nonneg (α := ℝ) k]

theorem SizeOK.cover_small (h : SizeOK Q τ u k) (hw : Window δ k)
    (hm : 8 ≤ width k) :
    coverFailure (population u) k (trialSize Q τ u k) (weightAt δ k) (trialCount δ u k) ≤
      k*exp (-(k:ℝ)) := by
  unfold coverFailure
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (h.many_hits hw hm))) (by positivity)

theorem SizeOK.column_ratio (h : SizeOK Q τ u k) :
    (Q:ℝ)^(trialSize Q τ u k+k) / Q^height u k =
      Q^k * (1/(Q:ℝ)^threshold Q (max τ 4) u k) := by
  have he : 0 < (Q:ℝ) := by exact_mod_cast (by have := h.field; omega : 0 < Q)
  let g := threshold Q (max τ 4) u k
  have hs : g ≤ height u k := by
    have hh : 4*g ≤ dimension u := h.threshold_max
    unfold height
    omega
  rw [pow_add,mul_one_div,div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm,← pow_add,trialSize,Nat.sub_add_cancel hs,mul_comm]

end Juntas.Decoding
