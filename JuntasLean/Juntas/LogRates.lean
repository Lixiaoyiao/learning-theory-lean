import Juntas.EntropyLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The basic logarithmic substitution in Theorem 1. Here log is
natural inside estimates, and Nat.log 2 is used for bit counts. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE

theorem d_log_le {d : ℕ} (hd : 1 ≤ d) :
    (Nat.log 2 d : ℝ)*log 2 ≤ log d := by
  have h : (2:ℝ)^Nat.log 2 d ≤ d := by
    exact_mod_cast Nat.pow_log_le_self 2 (show d ≠ 0 by omega)
  simpa only [log_pow] using log_le_log (by positivity) h

theorem bits_as_log {d : ℕ} (hd : 2 ≤ d) :
    (qBits d:ℝ)*log 2 ≤ 960*log d := by
  have hl := d_log_le (show 1 ≤ d by omega)
  have hh : log 2 ≤ log d := log_le_log (by norm_num) (by exact_mod_cast hd)
  have hp : (qBits d:ℝ) ≤ 480*((Nat.log 2 d:ℝ)+1) := by exact_mod_cast bits_bound hd
  linarith [mul_le_mul_of_nonneg_right hp (log_pos (by norm_num : (1:ℝ)<2)).le]

theorem sparsity_sqrt {d : ℕ} (hd : 2 ≤ d) :
    √(d:ℝ) ≤ sparsity d ∧ (sparsity d : ℝ) + 1 ≤ 3*√(d:ℝ) := by
  obtain ⟨_,_,hh,hk⟩ := sqrt_parameters (show 1 ≤ d by omega)
  have hr : (1:ℝ) ≤ √(d:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show 1^2 ≤ d by omega)
  have hn : (Nat.sqrt d:ℝ) ≤ √(d:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),pow_two]
    exact_mod_cast Nat.sqrt_le d
  constructor
  · rw [Real.sqrt_le_iff,pow_two]
    exact ⟨by positivity,by exact_mod_cast hh⟩
  have he : (sparsity d:ℝ) ≤ (Nat.sqrt d:ℝ) + 1 := by exact_mod_cast hk
  linarith

theorem input_lower {d : ℕ} (hd : 2 ≤ d) :
    √(d:ℝ) ≤ log (logInput d) := by
  have hs := size_log hd
  have hn : (logColumns d : ℝ) ≤ logInput d := by exact_mod_cast hs.2.2
  have hp : 0 < logColumns d := by unfold logColumns; positivity
  refine le_trans ?_ (log_le_log (by positivity) hn)
  unfold logColumns logDim
  push_cast
  rw [Real.log_pow]
  push_cast
  have hc : (1:ℝ) ≤ qBits d := by exact_mod_cast qBits_pos d
  have hh : 1/2 ≤ log 2 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at he
    linarith
  have h₁ : 1 ≤ 12 * (qBits d:ℝ) * log 2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (sparsity d:ℝ)+1 by positivity)
  linarith [(sparsity_sqrt hd).1]

theorem input_exponent {d : ℕ} (_hd : 2 ≤ d) : logInput d ≤ 2^(3*logDim d) := by
  have hh : 9*qBits d ≤ logDim d := by
    unfold logDim
    exact le_trans (by omega : 9*qBits d ≤ 12*qBits d) (Nat.le_mul_of_pos_right _ (by omega))
  have hp := qBits_pos d
  have hu : 9*qBits d ≤ logColumns d := hh.trans (Nat.lt_two_pow_self).le
  have hl : 1 ≤ logColumns d := by omega
  rw [logInput,show 3*logDim d = logDim d+(logDim d + logDim d) by ring,pow_add,pow_add]
  change _ ≤ logColumns d * (logColumns d * logColumns d)
  exact Nat.mul_le_mul hu (by nlinarith)

theorem log_input_bound {d : ℕ} (hd : 2 ≤ d) :
    log (logInput d) ≤ 110000 * log d * √(d:ℝ) := by
  have hp : 0 < logInput d := by
    have := qBits_pos d
    unfold logInput; positivity
  have he : (logInput d:ℝ) ≤ (2:ℝ)^(3*logDim d) := by exact_mod_cast input_exponent hd
  refine le_trans (log_le_log (by positivity) he) ?_
  rw [log_pow,logDim]
  push_cast
  have hb := bits_as_log hd
  have hs := (sparsity_sqrt hd).2
  have hl : 0 ≤ log d := log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have ht := mul_le_mul hb hs (by positivity) (by positivity)
  linarith [mul_nonneg hl (sqrt_nonneg (d:ℝ))]

theorem input_small {β : ℝ} (hb : 1/2 < β) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, log (logInput d) ≤ ε*(d:ℝ)^β := by
  have ht := (isLittleO_log_rpow_atTop (r := β-1/2) (by linarith)).bound
    (show 0 < ε/110000 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,eventually_ge_atTop 2] with d hh hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hp _)] at hh
  have hm := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hh) (sqrt_nonneg (d:ℝ))
  refine (log_input_bound hd).trans ?_
  have hr : (d:ℝ)^β = (d:ℝ)^(β-1/2) * √(d:ℝ) := by
    rw [sqrt_eq_rpow,← rpow_add hp,sub_add_cancel]
  rw [hr]
  linarith only [hm]

theorem logInput_small : Subexp logInput := by
  intro c hc
  filter_upwards [input_small (by norm_num : (1:ℝ)/2 < 1) hc,eventually_ge_atTop 2] with d hh hd
  have hp : 0 < logInput d := by
    have := qBits_pos d
    unfold logInput; positivity
  rw [rpow_one] at hh
  exact (log_le_iff_le_exp (by positivity)).mp hh

theorem log_reduction {m : ℕ → ℕ} {c : ℝ} (hc : 1 ≤ c) (hm : Subexp m) :
    ∀ᶠ d in atTop, Learns (logInput d) (logRelevance d) (m d) → SourceGap d (c^2*d) (1/3) := by
  have hN : Subexp logColumns := logInput_small.mono
    ((eventually_ge_atTop 2).mono fun _ hd => (size_log hd).2.2)
  apply reduction_eventually hc hN hm log_entropy
  · filter_upwards [eventually_ge_atTop 2] with d hd
    exact ⟨by unfold sparsity; omega,(size_log hd).1,(sqrt_parameters (by omega : 1 ≤ d)).2.1⟩
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact ⟨le_refl _,(size_log hd).2.1⟩

end Juntas.LWE
