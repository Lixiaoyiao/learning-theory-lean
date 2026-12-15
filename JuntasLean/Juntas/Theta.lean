import Juntas.Condition
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Poisson summation with a real shift and an explicit exponential
tail, uniform in the shift. V denotes squared width. -/
noncomputable section
open Real
open scoped BigOperators
namespace Juntas.Gaussian

def theta (V x : ℝ) := ∑' n : ℤ, Real.exp (-π / V * ((n:ℝ)-x)^2)
def phase (V x : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-π * (V:ℂ) * (n:ℂ)^2 + 2*π*(Complex.I*x)*n)

theorem theta_identity {V : ℝ} (hv : 0 < V) (x : ℝ) :
    (∑' n : ℤ, phase V x n) = (((theta V x / √V : ℝ)) : ℂ) := by
  unfold phase
  rw [Complex.tsum_exp_neg_quadratic (a := (V:ℂ)) (by simpa using hv) (Complex.I*x)]
  have he : Complex.I * (Complex.I * (x:ℂ)) = -(x:ℂ) := by
    rw [← mul_assoc,← sq,Complex.I_sq,neg_one_mul]
  rw [div_eq_inv_mul (theta V x),theta,Real.sqrt_eq_rpow]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_cpow hv.le,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_tsum,
    Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast,
    Complex.ofReal_add,he,sub_eq_add_neg,one_div]

theorem phase_norm (V x : ℝ) (n : ℤ) : ‖phase V x n‖ = Real.exp (-π*V*(n:ℝ)^2) := by
  rw [phase,Complex.norm_exp]
  have he : -π * (V:ℂ) * (n:ℂ)^2 + 2*π*(Complex.I*x)*n =
      ((-π*V*(n:ℝ)^2 : ℝ):ℂ) + ((2*π*x*n : ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]

def ratio (V : ℝ) := exp (-π*V)

theorem ratio_small {V : ℝ} (hv : 1 ≤ V) : ratio V < 1/8 := by
  have hh : 8 < exp (π*V) := by
    have hu : (8:ℝ) < exp (3*1) := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      have h2 := pow_lt_pow_left₀ exp_one_gt_two (by norm_num) (by decide : 3 ≠ 0)
      norm_num at h2 ⊢
      exact h2
    exact hu.trans_le (Real.exp_le_exp.mpr (by nlinarith [pi_gt_three]))
  unfold ratio
  rw [neg_mul,exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hh

theorem phase_tail {V : ℝ} (hv : 1 ≤ V) (x : ℝ) :
    ‖(∑' n : ℤ, phase V x n) - 1‖ ≤ 3 * ratio V := by
  let r := ratio V
  have hr : 0 < r := exp_pos _
  have hs : r < 1/8 := ratio_small hv
  have hg := (hasSum_geometric_of_lt_one hr.le (show r < 1 by linarith)).mul_left r
  have he (n : ℕ) : ‖phase V x (n+1)‖ ≤ r * r^n := by
    rw [phase_norm,← pow_succ',show r = exp (-π*V) from rfl,← Real.exp_nat_mul,
      Real.exp_le_exp]
    push_cast
    have hp : 0 < π*V := mul_pos pi_pos (by linarith)
    have hh : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [mul_le_mul_of_nonneg_left hh hp.le]
  have he' (n : ℕ) : ‖phase V x (-(n+1))‖ ≤ r * r^n := by
    simpa only [phase_norm,Int.cast_neg,neg_sq] using he n
  have hp := Summable.of_norm_bounded hg.summable he
  have hn := Summable.of_norm_bounded hg.summable he'
  have hpn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hg.summable
  have hnn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he' hg.summable
  have hpos := (norm_tsum_le_tsum_norm hpn).trans
    ((hpn.tsum_le_tsum he hg.summable).trans_eq hg.tsum_eq)
  have hneg := (norm_tsum_le_tsum_norm hnn).trans
    ((hnn.tsum_le_tsum he' hg.summable).trans_eq hg.tsum_eq)
  rw [tsum_of_add_one_of_neg_add_one (f := phase V x) hp hn, show phase V x 0 = 1 by simp [phase],
    add_right_comm,add_sub_cancel_right]
  apply le_trans (norm_add_le _ _)
  apply le_trans (add_le_add hpos hneg)
  change r * (1-r)⁻¹ + r * (1-r)⁻¹ ≤ 3*r
  have ht : 0 < 1-r := by linarith
  field_simp
  linarith

theorem theta_relative {V : ℝ} (hv : 1 ≤ V) (x : ℝ) :
    |theta V x / √V - 1| ≤ 3 * exp (-π*V) := by
  have h := phase_tail hv x
  rw [theta_identity (by linarith : 0 < V)] at h
  simpa only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] using h

end Juntas.Gaussian
