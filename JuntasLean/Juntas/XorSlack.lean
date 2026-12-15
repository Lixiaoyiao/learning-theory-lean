import Juntas.CappedRank

/-! A linear number of rejection attempts is sufficient. This bound
also handles small row counts without an asymptotic side condition. -/
noncomputable section
namespace Juntas.XOR
open Decoding

def attempts (M : ℕ) := 16 + 2*M
def fee (M j : ℕ) :=
  (hybridPenalty M (1/2^j) 0 (1/2^j) + 1/2^j + 2*(1/2^j)) * M

theorem fee_small (M : ℕ) : fee M (attempts M) ≤ 1/100 := by
  have he : (M:ℝ) ≤ 2^M := by exact_mod_cast Nat.lt_two_pow_self.le
  have hp : (1:ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  have h : ((7:ℝ)+2*M)*M ≤ (7+2*2^M)*2^M := by gcongr
  rw [show fee M (attempts M) = (7+2*(M:ℝ))*M / (2^16*(2^M)^2) by
    unfold fee attempts hybridPenalty
    rw [pow_add,mul_comm 2 M,pow_mul]
    ring]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (2:ℝ)^M by positivity)]

theorem xor_margin {x y p h r : ℝ} {M : ℕ} (hm : 0 < M)
    (hp : 1-h-r - (hybridPenalty M (1/2^attempts M) 0 (1/2^attempts M)
      + 1/2^attempts M)*M + x * M ≤ p)
    (hg : |x-y| ≤ 2*(1/2^attempts M))
    (hh : h ≤ 1/100) (hr : r ≤ 1/100) :
    1/2 < p ∨ 1/(40*M) ≤ |y| := by
  by_cases he : 1/(40*M) ≤ |y|
  · exact .inr he
  left
  have hy := (abs_lt.mp (lt_of_not_ge he)).1
  rw [← neg_div,div_lt_iff₀ (by positivity)] at hy
  have hs := fee_small M
  unfold fee at hs
  linarith only [hs,hy,hp,hh,hr,mul_le_mul_of_nonneg_right (abs_le.mp hg).1
    (Nat.cast_nonneg (α := ℝ) M)]

end Juntas.XOR
