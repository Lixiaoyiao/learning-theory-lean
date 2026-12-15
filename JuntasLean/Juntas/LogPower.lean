import Juntas.LogScales
import Juntas.LogRates

/-! Powers of the ceiling binary logarithm. Working on the integer
logarithm first avoids losses from rounding the iterated logarithm. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas

theorem clog_tends : Tendsto (Nat.clog 2) atTop atTop :=
  tendsto_atTop_mono (Nat.log_le_clog 2) log2_tends

theorem subexp_le_pow_two {T : ℕ → ℕ} (h : Subexp T) :
    ∀ᶠ n in atTop, T n ≤ 2^(n-1) := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [h (log 2/2) (by positivity),eventually_ge_atTop 2] with n hn hh
  have he : (T n:ℝ) ≤ 2^(n-1) := by
    apply hn.trans
    rw [← le_log_iff_exp_le (by positivity),log_pow,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
    have hu : (2:ℝ) ≤ n := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_right hu hl.le]
  exact_mod_cast he

theorem clog_power (C p : ℕ) :
    ∀ᶠ n in atTop, C*(Nat.clog 2 n)^p ≤ n := by
  have h := (Subexp.constant C).mul (Subexp.index.pow p)
  filter_upwards [clog_tends.eventually (subexp_le_pow_two h),eventually_ge_atTop 2]
    with n hn h₂
  exact hn.trans (Nat.pow_pred_clog_lt_self (by decide) h₂).le

theorem clog_adjacent {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Nat.clog 2 n ∧ Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  have h₀ : 2^1 ≤ n := by simpa using hn
  exact ⟨(Nat.le_log_of_pow_le (by decide) h₀).trans (Nat.log_le_clog _ _),
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le⟩

theorem clog_two_mul {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n ≤ 2*Nat.log 2 n := by
  have h₁ := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn : 2^1 ≤ n)
  have h₂ := (clog_adjacent hn).2
  omega

theorem upper_clog_bits {d : ℕ} (hd : 2 ≤ d) :
    LWE.qBits d ≤ 960 * Nat.clog 2 d := by
  have := LWE.bits_bound hd
  have := (clog_adjacent hd).1
  have := Nat.log_le_clog 2 d
  omega

def ddIndex (n : ℕ) := Nat.clog 2 (Nat.clog 2 n)
def ddPad (n : ℕ) := 2^(2^ddIndex n:ℕ)

theorem padding_lower (n : ℕ) : n ≤ ddPad n :=
  (Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem padding_upper {n : ℕ} (hn : 2 ≤ n) : ddPad n ≤ n^2 := by
  let j := ddIndex n
  by_cases h : j = 0
  · rw [ddPad,show ddIndex n = 0 from h,pow_zero,pow_one]
    exact hn.trans (Nat.le_self_pow (by decide) _)
  have hh : 2^(2^(j-1):ℕ) < n := by
    by_contra! he
    have ht := Nat.clog_le_of_le_pow (Nat.clog_le_of_le_pow he)
    change j ≤ j-1 at ht
    omega
  have hs := Nat.pow_le_pow_left hh.le 2
  rw [← pow_mul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)] at hs
  exact hs

end Juntas
