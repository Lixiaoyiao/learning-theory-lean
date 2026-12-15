import Juntas.LogPower
import Juntas.PowerClock

/-! Base length and relevance of the padded iid core. The ceiling
is retained on both sides of the power estimate. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Pairing
open LWE

def amount (d : ℕ) := 256*(d:ℝ)*(qBits d:ℝ)^2
def lengthAt (α : ℝ) (d : ℕ) := ⌈(amount d)^(1/(1+α))⌉₊
def inputLength (α : ℝ) (d : ℕ) := 2^lengthAt α d
def innerLog (α : ℝ) (d : ℕ) := ⌊(lengthAt α d:ℝ)^α/2⌋₊
def columnsAt (α : ℝ) (d : ℕ) := 2^innerLog α d
def sparsityAt (α : ℝ) (d : ℕ) := lengthAt α d / (18*qBits d)
def coreSize (α : ℝ) (d : ℕ) := 9*qBits d*(columnsAt α d+1)

variable {α β : ℝ} {d : ℕ}

theorem amount_ge (hd : 1 ≤ d) : (d:ℝ) ≤ amount d := by
  have he : (1:ℝ) ≤ qBits d := by exact_mod_cast qBits_pos d
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold amount
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ he (n := 2)) (Nat.cast_nonneg (α := ℝ) d)]

theorem amount_pos (hd : 1 ≤ d) : 0 < amount d :=
  lt_of_lt_of_le (by exact_mod_cast hd) (amount_ge hd)

theorem length_lower (ha : 0 < α) (hd : 1 ≤ d) :
    amount d ≤ (lengthAt α d:ℝ)^(1+α) := by
  have hx := amount_pos hd
  have hp : 0 < 1+α := by positivity
  have he : ((amount d)^(1/(1+α)))^(1+α) = amount d := by
    rw [← rpow_mul hx.le,div_mul_cancel₀ _ hp.ne',Real.rpow_one]
  exact he.symm.le.trans (rpow_le_rpow (by positivity) (Nat.le_ceil _) hp.le)

theorem length_pos (_ha : 0 < α) (hd : 1 ≤ d) : 1 ≤ lengthAt α d := by
  have hx := amount_pos hd
  exact Nat.ceil_pos.mpr (by positivity)

theorem length_upper (ha : 0 < α) (ha' : α ≤ 1) (hd : 1 ≤ d) :
    (lengthAt α d:ℝ)^(1+α) ≤ 4*amount d := by
  have hx := amount_pos hd
  have hp : 0 < 1+α := by positivity
  have hh : 1 ≤ amount d := (by exact_mod_cast hd : (1:ℝ) ≤ d).trans (amount_ge hd)
  have hb : (lengthAt α d:ℝ) ≤ 2*(amount d)^(1/(1+α)) := by
    unfold lengthAt
    have he := one_le_rpow hh (show 0 ≤ 1/(1+α) by positivity)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ amount d ^ (1/(1+α)) by positivity)]
  refine (rpow_le_rpow (by positivity) hb hp.le).trans ?_
  rw [mul_rpow (by norm_num) (by positivity),← rpow_mul hx.le,div_mul_cancel₀ _ hp.ne',
    Real.rpow_one]
  apply mul_le_mul_of_nonneg_right _ hx.le
  refine le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show 1+α ≤ 2 by linarith)) ?_
  norm_num

theorem length_square (ha : 0 < α) (ha' : α ≤ 1) (hd : 1 ≤ d) :
    d ≤ (lengthAt α d)^2 := by
  have ht : 1 ≤ (lengthAt α d:ℝ) := by exact_mod_cast length_pos ha hd
  have he := ((amount_ge hd).trans (length_lower ha hd)).trans
    (rpow_le_rpow_of_exponent_le ht (show 1+α ≤ 2 by linarith))
  rw [Real.rpow_ofNat] at he
  exact_mod_cast he

theorem length_tends (ha : 0 < α) (ha' : α ≤ 1) : Tendsto (lengthAt α) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (n^2)] with d hd hh
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    (hh.trans (length_square ha ha' hd))

theorem inputLength_tends (ha : 0 < α) (ha' : α ≤ 1) :
    Tendsto (inputLength α) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) (length_tends ha ha')

theorem bits_little (hβ : 0 < β) :
    Little (fun d => (qBits d:ℝ)) (sourceScale β) := by
  intro ε he
  have h := (isLittleO_log_rpow_atTop hβ).bound (show 0 < ε/1920 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 2] with d hh hd
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg d) β)] at hh
  have hlog : 1/2 ≤ log 2 := by
    have hx := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at hx
    linarith
  unfold sourceScale
  linarith only [bits_as_log hd,(le_abs_self _).trans hh,
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (qBits d))]

end Juntas.Pairing
