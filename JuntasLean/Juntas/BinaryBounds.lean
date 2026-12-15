import Juntas.BinarySimulation
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-! Explicit finite inequalities for the binary tradeoff. L denotes the
number of bits of noise precision, e.g. ⌈log₂ N / 4⌉. -/
noncomputable section
namespace Juntas
variable {N L b M r a s : ℕ}

theorem binary_diagonal (hb : 2*b+1 ≤ L) :
    (2:ℝ)^b * (b * (1/(2:ℝ)^L)) < 1/2 := by
  have hh : (b:ℝ) < 2^b := by exact_mod_cast Nat.lt_two_pow_self
  have h : (2:ℝ)^(2*b+1) ≤ 2^L := pow_le_pow_right₀ (by norm_num) hb
  rw [show 2*b+1 = b+b+1 by omega,pow_add,pow_add,pow_one] at h
  field_simp
  linarith [mul_lt_mul_of_pos_left hh (show (0:ℝ) < 2^b by positivity)]

theorem binary_loss_power (hL : 128 ≤ L) (hn : N ≤ 2^(4*L)) :
    binaryLoss b (1/2^L)^512 * (N:ℝ)^b ≤ 1 := by
  have he : 512*b + 4*L*b ≤ L*(b/64+1)*512 := by
    have hl : 512*b ≤ 4*L*b := by nlinarith
    nlinarith [Nat.mul_le_mul_left L (show b ≤ (b/64+1)*64 by omega)]
  have hN : (N:ℝ) ≤ (2:ℝ)^(4*L) := by exact_mod_cast hn
  unfold binaryLoss
  rw [div_pow,one_pow,mul_one_div,div_pow,div_mul_eq_mul_div,
    div_le_one (by positivity),← pow_mul,← pow_mul,← pow_mul]
  calc
    _ ≤ (2:ℝ)^(b*512) * (2^(4*L))^b := by gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      linarith

theorem binary_loss_budget (hL : 128 ≤ L) (hn : N ≤ 2^(4*L))
    (hm : (6*M)^512 ≤ N^b) :
    M * binaryLoss b (1/2^L) ≤ (1:ℝ)/6 := by
  have he : (6*(M:ℝ))^512 ≤ (N:ℝ)^b := by exact_mod_cast hm
  have hh : (6*(M:ℝ) * binaryLoss b (1/2^L))^512 ≤ 1 := by
    rw [mul_pow,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left he (by unfold binaryLoss; positivity))
      (binary_loss_power hL hn)
  have hu : 6 * (M:ℝ) * binaryLoss b (1/2^L) ≤ 1 := by
    by_contra! h
    exact (one_lt_pow₀ h (by decide : (512:ℕ) ≠ 0)).not_ge hh
  linarith

set_option exponentiation.threshold 600 in
theorem capped_budget (hN : 2406 ≤ N) (hs : 1024 * (s+1) ≤ b)
    (hm : M ≤ (N^2)^s + 400) : (6*M)^512 ≤ N^b := by
  have hn : 1 ≤ N := by omega
  have hp := one_le_pow₀ (n := s) (one_le_pow₀ (n := 2) hn)
  have ht : 6*M ≤ N^(2*s+1) := by
    rw [pow_succ,pow_mul]
    nlinarith
  apply (Nat.pow_le_pow_left ht 512).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hn (by omega)

def sparseWeight (r b : ℕ) := r/b - 1

theorem sparse_weight_bounds (hb : 3 ≤ b) (hr : 4*b ≤ r) :
    1 ≤ sparseWeight r b ∧ b*(sparseWeight r b+1) ≤ r ∧
    r ≤ 2*b*sparseWeight r b ∧ 2*sparseWeight r b ≤ r := by
  have ht : 4 ≤ r/b := (Nat.le_div_iff_mul_le (by omega)).mpr hr
  have h₁ := Nat.div_mul_le_self r b
  have h₂ := (Nat.div_lt_iff_lt_mul (show 0 < b by omega)).mp (Nat.lt_succ_self (r/b))
  unfold sparseWeight
  have h₃ : r/b = r/b - 1 + 1 := by omega
  refine ⟨by omega,?_,?_,?_⟩
  · rw [← h₃,mul_comm]; exact h₁
  · nlinarith
  · nlinarith

theorem sparse_size (hN : 2 ≤ N) (hb : 2*b ≤ N) : b * (N+1) ≤ N^2 := by
  nlinarith

end Juntas
