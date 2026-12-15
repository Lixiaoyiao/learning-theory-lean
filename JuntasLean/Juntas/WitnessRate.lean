import Juntas.LogPower
import Juntas.Endpoint
import Juntas.WalshBudget
import Juntas.Coupon

/-! Exponent of the Fourier attack on the logarithmic schedule.
We count all n^h words with repetition and allow an arbitrary fixed
polynomial overhead in the input length and both tape lengths. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Spectral
open LWE

def order (d : ℕ) := 9*qBits d + 9*sparsity d + 1
def active (d : ℕ) := 9*qBits d*(sparsity d+1)
def scale (d : ℕ) := (logRelevance d : ℝ) * log (logInput d)

theorem bits_tend : Tendsto qBits atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ log2_tends
  filter_upwards [eventually_ge_atTop 2] with d hd
  have h := Nat.log_mono_right (b := 2) (kfits hd)
  rwa [Nat.log_pow (by decide : 1 < 2)] at h

theorem active_tend : Tendsto sparsity atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k*k),eventually_ge_atTop 1] with d h hd
  have hh := h.trans (sqrt_parameters hd).2.2.1
  nlinarith

theorem low_order : Little (fun d => (order d:ℝ)) (fun d => (logRelevance d:ℝ)) := by
  intro ε he
  have hb : Tendsto (fun d => (qBits d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp bits_tend
  have hk : Tendsto (fun d => (sparsity d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp active_tend
  filter_upwards [hb.eventually (eventually_ge_atTop (4/ε)),hk.eventually
    (eventually_ge_atTop (4/ε)),eventually_ge_atTop 2] with d h₁ h₂ hd
  have h₃ : (9:ℝ)*qBits d*(sparsity d+1) ≤ logRelevance d := by
    exact_mod_cast (size_log hd).2.1
  have hh : (1:ℝ) ≤ qBits d := by exact_mod_cast qBits_pos d
  have h₄ := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp h₁) (Nat.cast_nonneg (α:=ℝ) (sparsity d))
  have h₅ := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp h₂) (Nat.cast_nonneg (α:=ℝ) (qBits d))
  unfold order
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₃ he.le,(div_le_iff₀ he).mp h₁]

theorem scale_tend : Tendsto scale atTop atTop := by
  have hr : Tendsto (fun d => (logRelevance d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (log2_tends.comp input_tends)
  exact hr.atTop_mul_atTop₀ (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp input_tends))

theorem probe_rate : Fast scale (fun d => (logInput d)^order d) := by
  apply Fast.of_log
  intro ε he
  filter_upwards [low_order ε he,input_tends.eventually (eventually_ge_atTop 1)] with d hn hd
  rw [Nat.cast_pow,log_pow,scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (log_nonneg (by exact_mod_cast hd))

theorem tapes_fit :
    ∀ᶠ d in atTop, 2^active d ≤ logInput d ∧ active d ≤ logInput d := by
  filter_upwards [eventually_ge_atTop 2,input_tends.eventually (eventually_ge_atTop 1)]
    with d hd hn
  have hh : 2^active d ≤ logInput d := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (size_log hd).2.1).trans (Nat.pow_log_le_self 2 (by omega))
  exact ⟨hh,Nat.lt_two_pow_self.le.trans hh⟩

theorem attack_rate (p : ℕ) :
    Fast scale (fun d => (logInput d)^order d *
      (logInput d + count (logInput d) (active d) + draws (active d))^p) := by
  have hr : Tendsto (fun n => (Nat.log 2 n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp log2_tends
  have hn : Fast scale logInput := (logScale_index _ hr).comp input_tends
  have hh : Fast scale (fun d => 2^active d) := hn.mono (tapes_fit.mono fun _ h => h.1)
  have hk : Fast scale active := hn.mono (tapes_fit.mono fun _ h => h.2)
  have hc : Fast scale (fun d => count (logInput d) (active d)) :=
    ((Fast.const scale_tend 8).mul (hh.pow 2 scale_tend)).mul
      (hn.add (Fast.const scale_tend 5) scale_tend)
  have ht : Fast scale (fun d => draws (active d)) :=
    hh.mul (hk.add (Fast.const scale_tend 2) scale_tend)
  exact probe_rate.mul (((hn.add hc scale_tend).add ht scale_tend).pow p scale_tend)

end Juntas.Spectral
