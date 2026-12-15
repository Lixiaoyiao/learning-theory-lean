import Juntas.Growth
import Juntas.Dimensions
import Juntas.Reuse

/-! The source matrix has d³ rows. Even a loose parity bound of 3/4
is sufficient for negligible leakage in d+1 columns. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE
open Gaussian

theorem tau_bound {d : ℕ} (hd : 2 ≤ d) :
    parityBound ((d:ℝ)^4) ≤ 3/4 := by
  have hp : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hh : (16:ℝ) ≤ (d:ℝ)^4 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp 4)
  have he : (32:ℝ) ≤ exp (π*((d:ℝ)^4/4)) := by
    have hx := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 5
    rw [← Real.exp_nat_mul] at hx
    norm_num at hx
    exact hx.trans (exp_le_exp.mpr (by nlinarith [pi_gt_three]))
  rw [parityBound,neg_mul,Real.exp_neg,← one_div]
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 32) he]

set_option exponentiation.threshold 512 in
theorem modulus_log {d : ℕ} (hd : 2 ≤ d) :
    log (modulus d:ℝ) ≤ 480*d := by
  have ht : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn : (modulus d:ℝ) ≤ (d:ℝ)^480 := by exact_mod_cast base_poly hd
  refine le_trans (log_le_log (by exact_mod_cast NeZero.pos (modulus d)) hn) ?_
  rw [log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos ht]

theorem reuse_exp {d : ℕ} (hd : 4000 ≤ d) :
    ((modulus d : ℝ)^d * modulus d) * parityBound ((d:ℝ)^4) ^ (d^3)
      ≤ exp (-(1*d:ℝ)) := by
  have hp : 2 ≤ d := by omega
  have hh : (4000:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (modulus d:ℝ) := by exact_mod_cast NeZero.pos (modulus d)
  have ht : 0 ≤ parityBound ((d:ℝ)^4) := by unfold parityBound; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (tau_bound hp) _)
    (by positivity : 0 ≤ (modulus d:ℝ)^d*modulus d)) ?_
  rw [← pow_succ]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have hl : log (3/4) ≤ -(1/4) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)]
  have h₁ := mul_le_mul_of_nonneg_left (modulus_log hp) (show 0 ≤ (d:ℝ)+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (d:ℝ)^3 by positivity)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hh (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) d),Nat.cast_nonneg (α := ℝ) d]

theorem null_decay : ExpDecay (fun d => nullLoss d (modulus d)) := by
  have he : ExpDecay (fun d : ℕ => ((modulus d:ℝ)^d * modulus d) *
      parityBound ((d:ℝ)^4) ^ (d^3)) := by
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop 4000] with d hd
    have ht : 0 ≤ parityBound ((d:ℝ)^4) := by unfold parityBound; positivity
    rw [abs_of_nonneg (by positivity)]
    exact reuse_exp hd
  simpa only [nullLoss,repackLoss,hashLoss,SourceLength,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow] using he.half_root

theorem plant_decay : ExpDecay (fun d => plantLoss d (modulus d)) := by
  have h : ExpDecay (fun d : ℕ => exp (-π*((d:ℝ)^4/2))) := by
    apply exp_le_decay (by norm_num : (0:ℝ) < 1)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have he : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [pi_gt_three,show (d:ℝ) ≤ (d:ℝ)^4 from le_self_pow₀ he (by decide)]
  simpa only [plantLoss,Nat.cast_pow,Nat.cast_ofNat] using
    null_decay.add ((h.times (Subexp.constant 6)).times (Subexp.index.pow 3))

end Juntas.LWE
