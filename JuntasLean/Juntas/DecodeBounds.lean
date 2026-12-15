import Juntas.Transfer
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Concrete parameter checks for the decoding reduction. No limit
approximation is needed for the enormous fixed constants. -/
noncomputable section
open Real Finset
namespace Juntas.Decoding

def population (u : ℕ) := 2^(8*u)
def dimension (u : ℕ) := 2^(6*u)
def height (u k : ℕ) := dimension u + 512*k
def rate (u : ℕ) := (1:ℝ)/2^(3*u)

variable {u k : ℕ}
theorem rate_positive (u : ℕ) : 0 < rate u := by unfold rate; positivity
theorem rate_bound (u : ℕ) : rate u ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)

theorem population_size (u : ℕ) : 8*u ≤ population u := (Nat.lt_two_pow_self).le

theorem dimension_big (hu : 2 ≤ u) : 7 ≤ dimension u :=
  (by omega : 7 ≤ 6*u).trans (Nat.lt_two_pow_self).le

theorem rank_small (hd : 7 ≤ u) : (1:ℝ)/2^u ≤ 1/100 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by norm_num : (100:ℝ) ≤ 2^7) (pow_le_pow_right₀ (by norm_num) hd)

theorem space_for_lpn (hu : 3 ≤ u) (k : ℕ) :
    (population u - k)*512 ≤ dimension u ^2 := by
  apply (Nat.mul_le_mul_right 512 (Nat.sub_le _ _)).trans
  change 2^(8*u)*2^9 ≤ (2^(6*u))^2
  rw [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tiny_empty (hk : 32 ≤ k) : emptyRowCost k (k/2) ≤ 1/2 := by
  rw [emptyRowCost,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have h : k*2 ≤ 2^(512*(k/2)) := by
    apply le_trans (Nat.mul_le_mul_right 2 (show k ≤ 2^k from (Nat.lt_two_pow_self).le))
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

theorem tiny_sep (hk : 32 ≤ k) :
    separationCost k (k/2) / (1 - emptyRowCost k (k/2)) ≤ 1/100 := by
  have he := tiny_empty hk
  have ht := separation_exponent hk
  have hl : (1:ℝ)/2^(23*k) ≤ 1/200 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (200:ℝ) ≤ 2^8)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [div_le_iff₀ (by linarith)]
  linarith

set_option exponentiation.threshold 1024 in
theorem tiny_product (hu : 512 ≤ u) (hk : k ≤ 8*u) :
    ((k+k/2:ℕ):ℝ) * (2^512 * rate u) ≤ 1/8 := by
  have h : (k+k/2) * 2^512 * 8 ≤ 2^(3*u) := by
    have hh : k+k/2 ≤ 2^(u+4) := by
      rw [pow_add]
      have ht : u < 2^u := Nat.lt_two_pow_self
      omega
    apply le_trans (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right _ hh))
    change 2^(u+4)*2^512*2^3 ≤ _
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold rate
  rw [mul_one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

theorem rate_tiny (hu : 512 ≤ u) : 1024*rate u ≤ 1/2 := by
  rw [rate,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact le_trans (by norm_num : (1024:ℝ)*2 ≤ 2^11)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem pow_near_one {x : ℝ} (hx : 0 ≤ x) {m : ℕ}
    (hm : (m:ℝ)*x ≤ 1/8) : (1+x)^m ≤ 8/7 := by
  have h₀ := Real.add_one_le_exp x
  rw [add_comm] at h₀
  refine le_trans (pow_le_pow_left₀ (by positivity) h₀ m) ?_
  rw [← exp_nat_mul]
  have hl := Real.add_one_le_exp (-((m:ℝ)*x))
  rw [Real.exp_neg,← one_div] at hl
  have hh : (7:ℝ)/8 ≤ 1/exp (m*x) := by linarith
  rw [le_div_iff₀ (exp_pos _)] at hh
  linarith

set_option exponentiation.threshold 1024 in
theorem column_small (hu : 512 ≤ u) (hk : k ≤ 8*u) :
    columnCost (k+k/2) (2^512) (rate u) < 1/2 := by
  have ht := tiny_product hu hk
  have hp := rate_positive u
  have hl : (512:ℝ) ≤ 2^512 := le_trans (by norm_num : (512:ℝ) ≤ 2^9)
    (pow_le_pow_right₀ (by norm_num) (by decide))
  have he : ((k+k/2:ℕ):ℝ)*(512*rate u) ≤ 1/8 := by
    refine le_trans ?_ ht
    gcongr
  have hf : ((k+k/2:ℕ):ℝ)*(((2:ℝ)^512-1)*rate u) ≤ 1/8 := by
    refine le_trans ?_ ht
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sub_le_self _ zero_le_one) hp.le) (by positivity)
  have hq := pow_near_one (mul_nonneg (by linarith : 0 ≤ (2:ℝ)^512-1) hp.le) hf
  unfold columnCost
  rw [Nat.cast_pow,Nat.cast_ofNat]
  linarith

end Juntas.Decoding
