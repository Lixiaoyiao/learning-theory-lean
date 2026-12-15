import Juntas.LogRates

/-! Exponent translations used in Theorems 1 and 20. All estimates
are quantified over time functions; no complexity assumption is an
axiom of this file. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.LWE

def Below (β : ℝ) (T : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, (T d:ℝ) ≤ exp (ε * (d:ℝ)^β)

def endpoint (n : ℕ) := (log n)^2 / (log (log n))^2

theorem input_tends : Tendsto logInput atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hh : qBits d ≤ logDim d := by
    unfold logDim
    exact le_trans (by omega : qBits d ≤ 12*qBits d) (Nat.le_mul_of_pos_right _ (by omega))
  exact (kfits hd).trans ((Nat.pow_le_pow_right (by decide) hh).trans (size_log hd).2.2)

theorem poly_rate (k : ℕ) {β : ℝ} (hb : 1/2 < β) :
    Below β (fun d => (logInput d)^k) := by
  intro ε he
  filter_upwards [input_small hb (show 0 < ε/(k+1) by positivity),
    input_tends.eventually (eventually_ge_atTop 1)] with d hx hn
  have hp : 0 < logInput d := hn
  rw [Nat.cast_pow,← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  have hl : 0 ≤ log (logInput d) := Real.log_nonneg (by exact_mod_cast hn)
  field_simp at hx
  linarith

theorem endpoint_le {d : ℕ} (hd : 2 ≤ d) :
    endpoint (logInput d) ≤ 220000^2 * (d:ℝ) := by
  have h : 1 < (d:ℝ) := by exact_mod_cast hd
  have ht := log_pos h
  have hh := log_le_log (Real.sqrt_pos.mpr (by linarith)) (input_lower hd)
  rw [Real.log_sqrt (by linarith)] at hh
  have hp : 0 < log (log (logInput d)) := by linarith
  have hu := (log_input_bound hd).trans
    (mul_le_mul_of_nonneg_right
      (show 110000*log (d:ℝ) ≤ 220000*log (log (logInput d)) by linarith)
      (sqrt_nonneg _))
  have hl : 0 ≤ log (logInput d) := (sqrt_nonneg _).trans (input_lower hd)
  rw [endpoint,div_le_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ hl hu 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at he
  linarith

theorem endpoint_transfer (T : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (T n:ℝ) ≤ exp (ε * endpoint n)) :
    Subexp (T ∘ logInput) := by
  intro ε he
  filter_upwards [input_tends.eventually (h (ε/220000^2) (by positivity)),
    eventually_ge_atTop 2] with d hx hd
  refine hx.trans (exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left (endpoint_le hd) he.le]

theorem near_quadratic (T : ℕ → ℕ) {δ β K : ℝ} (_hd : 0 < δ) (hδ : δ < 1)
    (hb : 1-δ/2 < β) (hk : 0 < K)
    (h : ∀ᶠ n in atTop, (T n:ℝ) ≤ exp (K*(log n)^(2-δ))) :
    Below β (T ∘ logInput) := by
  intro ε he
  have h₂ : 0 < 2-δ := by linarith
  have h₃ : 1/2 < β/(2-δ) := (lt_div_iff₀ h₂).mpr (by linarith)
  let c := (ε/K)^(1/(2-δ))
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [input_tends.eventually h,input_small h₃ hc,eventually_ge_atTop 2] with d hx hu h₂d
  refine hx.trans (exp_le_exp.mpr ?_)
  have hl := (sqrt_nonneg _).trans (input_lower h₂d)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hl hu h₂.le) hk.le).trans ?_
  have heq : c^(2-δ) = ε/K := by
    unfold c
    rw [← rpow_mul (by positivity),div_mul_cancel₀ _ h₂.ne',rpow_one]
  rw [Real.mul_rpow hc.le (by positivity),heq,← rpow_mul (by positivity),
    div_mul_cancel₀ _ h₂.ne',← mul_assoc,mul_div_cancel₀ _ hk.ne']

theorem Below.subexp {T : ℕ → ℕ} {β : ℝ} (h : Below β T) (hb : β ≤ 1) : Subexp T := by
  intro ε he
  filter_upwards [h ε he,eventually_ge_atTop 1] with d hx hd
  refine hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ he.le))
  simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ d by exact_mod_cast hd) hb

end Juntas.LWE
