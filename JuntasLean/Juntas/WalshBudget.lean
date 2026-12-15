import Juntas.Concentration

/-! One shared tape for all masks. Bounding the error even on all 2^n
tests needs only a linear factor in n, without enumerating all masks. -/
noncomputable section
open Real
namespace Juntas.Spectral

def count (n r : ℕ) := 8 * (2^r)^2 * (n+5)
def radius (r : ℕ) : ℝ := 1 / (2 * 2^r)

theorem radius_pos (r : ℕ) : 0 < radius r := by unfold radius; positivity
theorem count_pos (n r : ℕ) : 0 < count n r := by unfold count; positivity

theorem risk_bound (n r : ℕ) :
    (2:ℝ)^n * (2 * exp (-(count n r : ℝ) * radius r^2 / (2*(1:ℝ)^2))) ≤ 1/16 := by
  have he : -(count n r : ℝ) * radius r^2 / (2*(1:ℝ)^2) = -((n:ℝ)+5) := by
    unfold count radius
    push_cast
    field_simp
    ring
  rw [he,exp_neg,← mul_assoc,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul]
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp (1:ℝ)] : 2 ≤ exp 1) (n+5)
  rw [← exp_nat_mul,Nat.cast_add,Nat.cast_ofNat,mul_one,pow_add] at ht
  linarith

end Juntas.Spectral
