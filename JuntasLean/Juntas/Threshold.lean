import Juntas.QueryScale
import Mathlib.Data.Real.Archimedean

/-! The query threshold, the moment order and the auxiliary
codimension. In the numerator of log_Q N natural logarithms cancel
the same change of base in the denominator. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding

def threshold (Q : ℕ) (τ : ℝ) (u k : ℕ) := ⌈τ*scale u k/log Q⌉₊
def momentOrder (u k : ℕ) := height u k * (8*u)^4
def trialSize (Q : ℕ) (τ : ℝ) (u k : ℕ) := height u k - threshold Q (max τ 4) u k

variable {Q u k : ℕ} {τ : ℝ}

theorem natural_log_two : 1/2 ≤ log 2 := by
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at he
  linarith

theorem size_sandwich (u : ℕ) : 4*(u:ℝ) ≤ sizeLog u ∧ sizeLog u ≤ 8*u := by
  rw [sizeLog_eq]
  constructor
  · linarith [mul_le_mul_of_nonneg_left natural_log_two (by positivity : 0 ≤ (u:ℝ))]
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 2)) (by positivity : 0 ≤ (u:ℝ))]

theorem log_field (hQ : 2 ≤ Q) : 1/2 ≤ log Q :=
  natural_log_two.trans (log_le_log (by norm_num) (by exact_mod_cast hQ))

theorem threshold_ge (hQ : 2 ≤ Q) (τ : ℝ) (u k : ℕ) :
    τ*scale u k ≤ threshold Q τ u k * log Q :=
  (div_le_iff₀ (by linarith [log_field hQ] : 0 < log Q)).mp (Nat.le_ceil _)

theorem threshold_le (hQ : 2 ≤ Q) (hτ : 0 ≤ τ) (u k : ℕ) :
    threshold Q τ u k * log Q ≤ τ*scale u k + log Q := by
  have hl : 0 < log Q := by linarith [log_field hQ]
  have he := Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg hτ (scale_nonneg u k)) hl.le)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ hl] at he
  unfold threshold
  linarith

theorem power_threshold (hQ : 2 ≤ Q) (hτ : 0 ≤ τ) (u k : ℕ) :
    budget u k τ ≤ (Q:ℝ)^threshold Q τ u k ∧
      (Q:ℝ)^threshold Q τ u k ≤ Q*budget u k τ := by
  have he : 0 < (Q:ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have h₁ := exp_le_exp.mpr (threshold_ge hQ τ u k)
  have h₂ := exp_le_exp.mpr (threshold_le hQ hτ u k)
  rw [exp_nat_mul,exp_log he] at h₁
  rw [exp_nat_mul,exp_add,exp_log he,mul_comm] at h₂
  exact ⟨h₁,h₂⟩

theorem threshold_pos (hQ : 2 ≤ Q) (hτ : 0 < τ) (hu : 0 < u) (hk : 0 < k) :
    0 < threshold Q τ u k := by
  have hl : 0 < log Q := by linarith [log_field hQ]
  have hh : 0 < sizeLog u := lt_of_lt_of_le (by positivity) (size_sandwich u).1
  unfold threshold scale
  exact Nat.ceil_pos.mpr (by positivity)

theorem threshold_mono (hQ : 2 ≤ Q) {σ : ℝ} (h : τ ≤ σ) (u k : ℕ) :
    threshold Q τ u k ≤ threshold Q σ u k :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (scale_nonneg _ _))
    (by linarith [log_field hQ]))

theorem threshold_size (hQ : 2 ≤ Q) (hτ : 0 ≤ τ) (hu : 1 ≤ u) (hk : k ≤ 8*u) :
    threshold Q τ u k * log Q ≤ (64*τ+log Q)*(u:ℝ)^2 := by
  have hl : 0 ≤ log Q := by linarith [log_field hQ]
  have hh : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have he : (k:ℝ) ≤ 8*u := by exact_mod_cast hk
  have ht := mul_le_mul he (size_sandwich u).2 (sizeLog_nonneg _) (by positivity)
  refine (threshold_le hQ hτ u k).trans ?_
  unfold scale
  linarith [mul_le_mul_of_nonneg_left ht hτ,
    mul_le_mul_of_nonneg_left (one_le_pow₀ hh (n := 2)) hl]

end Juntas.Decoding
