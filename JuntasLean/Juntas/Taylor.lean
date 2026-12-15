import Juntas.Machin

/-! Small-argument exponential series and stable powering. The
formulas below evaluate in ℚ; the estimates are over ℝ. -/
open Finset Real
namespace Juntas.Numeric

def clip (x : ℚ) : ℚ := min 1 (max 0 x)
def series (x : ℚ) (p : ℕ) : ℚ := ∑ i ∈ range (p+1), x^i / i.factorial

theorem clip_range (x : ℚ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_error (x : ℚ) {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) :
    |y - (clip x:ℝ)| ≤ |y - x| := by
  unfold clip
  push_cast
  rcases le_total (x:ℝ) 0 with hx|hx
  · rw [max_eq_left hx,min_eq_right zero_le_one,sub_zero,abs_of_nonneg hy]
    exact le_trans (by linarith : y ≤ y-x) (le_abs_self _)
  rw [max_eq_right hx]
  rcases le_total (x:ℝ) 1 with he|he
  · rw [min_eq_right he]
  rw [min_eq_left he,abs_of_nonpos (by linarith : y-1 ≤ 0)]
  exact le_trans (by linarith : -(y-1) ≤ -(y-x)) (neg_le_abs _)

theorem series_error {x : ℚ} (h : |(x:ℝ)| ≤ 1/2) (p : ℕ) :
    |exp (x:ℝ)-(series x p:ℝ)| ≤ delta p := by
  have he : (series x p:ℝ) = ∑ i ∈ range (p+1), (x:ℝ)^i / i.factorial := by
    unfold series
    push_cast
    rfl
  rw [he]
  refine (Real.exp_bound (show |(x:ℝ)| ≤ 1 by linarith) (show 0 < p+1 by omega)).trans ?_
  have hf : (1:ℝ) ≤ (p+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp : 1 ≤ ((p+1:ℕ):ℝ) := by simp
  have hu : (((p+1).succ:ℕ):ℝ)/((p+1).factorial*(p+1:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity),Nat.cast_succ]
    nlinarith
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) hu (by positivity)
    (by positivity)).trans_eq ?_
  rw [pow_succ,delta]
  ring

theorem exp_diff {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |exp a-exp b| ≤ |a-b| := by
  have he (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ x) : exp x-exp y ≤ x-y := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add,sub_add_cancel] at h
    nlinarith [exp_le_one_iff.mpr hx]
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr h)),abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,neg_sub]
    exact he _ _ hb h
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact he _ _ ha h

theorem restore {x y δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (he : |x-y| ≤ δ) (n : ℕ) :
    |x^n-y^n| ≤ δ*n := by
  refine (abs_pow_sub_pow_le x y n).trans ?_
  rw [abs_of_nonneg hx,abs_of_nonneg hy]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left hx) (max_le hx' hy'))).trans
    (mul_le_mul_of_nonneg_right he (by positivity))

end Juntas.Numeric
