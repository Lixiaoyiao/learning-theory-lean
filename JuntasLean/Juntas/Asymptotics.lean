import Juntas.Growth
import Juntas.Thirteen

/-! Decay of the table and matrix-hybrid errors. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE
open Gaussian

theorem gaussian_cut_decay : ExpDecay (fun d : ℕ => cutLoss ((d:ℝ)^14) (truncRadius d)) := by
  have he : ExpDecay (fun d : ℕ => exp (-π*(truncRadius d:ℝ)^2 / (2*(d:ℝ)^14))) := by
    apply exp_le_decay (by norm_num : (0:ℝ) < 1)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have h : (1:ℝ) ≤ d := by exact_mod_cast hd
    have ht : (0:ℝ) < d := by linarith
    unfold truncRadius
    push_cast
    field_simp
    nlinarith [pi_gt_three]
  simpa [cutLoss] using he.times (Subexp.constant 4)

theorem small_cut_decay (c : ℝ) (hc : 1 ≤ c) :
    ExpDecay (fun d : ℕ => cutLoss (c^2*d) d) := by
  have he : ExpDecay (fun d : ℕ => exp (-π*(d:ℝ)^2/(2*(c^2*d)))) := by
    have hcp : 0 < c := by linarith
    apply exp_le_decay (by positivity : 0 < 1/c^2)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have ht : (0:ℝ) < d := by exact_mod_cast hd
    field_simp
    linarith [pi_gt_three]
  simpa [cutLoss] using he.times (Subexp.constant 4)

theorem precision_decay : ExpDecay (fun d => 1/(finitePrecision d:ℝ)) := by
  refine ⟨log 2,log_pos (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [abs_of_nonneg (by positivity),mul_comm (log 2),exp_neg,exp_nat_mul,exp_log (by norm_num),
    ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  unfold finitePrecision
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem approximation_decay :
    ExpDecay (fun d : ℕ => lawError ((d:ℝ)^14) (truncRadius d) (finitePrecision d)) := by
  have h₀ : Subexp (fun d => 2*truncRadius d+1) :=
    ((Subexp.constant 2).mul (Subexp.index.pow 8)).add (Subexp.constant 1)
  simpa only [mul_one_div,lawError] using gaussian_cut_decay.add (precision_decay.times h₀)

theorem table_decay {k m : ℕ → ℕ} (hk : Subexp k) (hm : Subexp m) :
    ExpDecay (fun d => tableLoss d (k d) (m d)) := by
  have h₀ := approximation_decay.times (hk.add (Subexp.constant 1))
  have h₁ := (h₀.times (Subexp.constant 9)).times (hm.add (Subexp.constant 400))
  simpa only [Nat.cast_ofNat,tableLoss,inputLoss] using h₁

theorem matrix_cost_decay : ExpDecay (fun d : ℕ => cost ((d:ℝ)^14)) := by
  have he : ExpDecay (fun d : ℕ => exp (-π*((d:ℝ)^14/6))) := by
    apply exp_le_decay (by norm_num : (0:ℝ) < 1/2)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hl : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hp : (d:ℝ) ≤ (d:ℝ)^14 := le_self_pow₀ hl (by decide)
    nlinarith [pi_gt_three]
  simpa only [Nat.cast_ofNat,cost] using he.times (Subexp.constant 12)

theorem rows_small {m : ℕ → ℕ} (hm : Subexp m) :
    Subexp (fun d => costRows (m d)) :=
  (hm.add (Subexp.constant 400)).mul (Subexp.constant 9)

def Entropy (N k : ℕ → ℕ) :=
  Tendsto (fun d => (modulus d:ℝ)^d / ((N d).choose (k d):ℝ)) atTop (𝓝 0)

theorem middle_tendsto {N k m : ℕ → ℕ} (hN : Subexp N) (hm : Subexp m) (he : Entropy N k) :
    Tendsto (fun d => middleLoss d (N d) (k d) (m d)) atTop (𝓝 0) := by
  have ht := (matrix_cost_decay.times hN).times (rows_small hm)
  have hu := ((matrix_cost_decay.times hN).add matrix_cost_decay).times (rows_small hm)
  have hv : Tendsto (fun d => entropyLoss (modulus d) d (N d) (k d)) atTop (𝓝 0) := by
    unfold Entropy at he
    simpa only [entropyLoss,Real.sqrt_zero,zero_div] using he.sqrt.div_const 2
  simpa only [middleLoss,matrixGap,zero_add] using (ht.tendsto.add hv).add hu.tendsto

end Juntas.LWE
