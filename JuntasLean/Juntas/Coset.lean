import Juntas.Gaussian
import Juntas.Theta

/-! Lemma 17, with an explicit absolute constant 6. The result is on
the integers before applying any map to a finite ring. -/
noncomputable section
open Real
namespace Juntas.Gaussian

variable {U V : ℝ} {a : ℤ} (hu : 0 < U) (hv : 0 < V) (ha : a ≠ 0)
def effective (U V : ℝ) (a : ℤ) := U*V/((U+V)*(a:ℝ)^2)
def center (U V : ℝ) (a r t : ℤ) := ((t:ℝ)*U/(U+V)-r)/a

include hu hv ha in
theorem complete (r t n : ℤ) :
    raw U (location a r n) * raw V (t-location a r n) =
    raw (U+V) t * exp (-π / effective U V a * ((n:ℝ)-center U V a r t)^2) := by
  unfold raw location center effective
  rw [← exp_add,← exp_add]
  push_cast
  congr 1
  have he : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  field_simp
  ring

def convolve (r : ℤ) := Discrete.sumLaw (coset hu ha r) (D hv) (location a r)
def scale (U V : ℝ) (a r : ℤ) :=
  Z (U+V)*√(effective U V a) / (partition U a r * Z V)

theorem convolve_formula (r t : ℤ) (hw : 1 ≤ effective U V a) :
    (convolve hu hv ha r).w t =
      (scale U V a r * (theta (effective U V a) (center U V a r t) / √(effective U V a))) *
      (D (add_pos hu hv)).w t := by
  rw [convolve,Discrete.sum_weight]
  have he (i : ℤ) : (coset hu ha r).w i * (D hv).w (t-location a r i) =
      (raw (U+V) t / (partition U a r * Z V)) *
        exp (-π / effective U V a * ((i:ℝ)-center U V a r t)^2) := by
    rw [D_w,show (coset hu ha r).w i = raw U (location a r i) / partition U a r from rfl,
      div_mul_div_comm,complete hu hv ha]
    ring
  simp_rw [he]
  rw [tsum_mul_left,D_w,scale,theta]
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans_le hw)
  have hz := Z_pos (add_pos hu hv)
  field_simp

theorem integer_coset_convolution (r : ℤ) (hw : 1 ≤ effective U V a) :
    Discrete.CloseD (6 * exp (-π * effective U V a))
      (convolve hu hv ha r) (D (add_pos hu hv)) := by
  have hs : 0 ≤ scale U V a r := by
    unfold scale
    have := Z_pos (add_pos hu hv)
    have := partition_pos hu ha r
    have := Z_pos hv
    positivity
  have hε : 3 * exp (-π * effective U V a) ≤ 1 := by
    have hh := ratio_small hw
    unfold ratio at hh
    linarith
  rw [show 6 * exp (-π * effective U V a) = 2 * (3 * exp (-π * effective U V a)) by ring]
  apply Discrete.CloseD.of_relative (a := scale U V a r) (by positivity) hε
  intro t
  rw [convolve_formula hu hv ha r t hw]
  have he := abs_le.mp (theta_relative hw (center U V a r t))
  have hn := (D (add_pos hu hv)).nonneg t
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hs) hn,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hs) hn⟩

theorem convolution_test (r : ℤ) (hw : 1 ≤ effective U V a) {g : ℤ → ℝ} (hg : Test g) :
    |(coset hu ha r).mean (fun i => (D hv).mean (fun j => g (location a r i + j))) -
      (D (add_pos hu hv)).mean g| ≤ 6 * exp (-π * effective U V a) := by
  have hh := integer_coset_convolution hu hv ha r hw g hg
  rwa [convolve,Discrete.sum_mean _ _ _ hg] at hh

theorem ordinary_convolution (hw : 1 ≤ U*V/(U+V)) {g : ℤ → ℝ} (hg : Test g) :
    |(D hu).mean (fun i => (D hv).mean (fun j => g (i+j))) -
      (D (add_pos hu hv)).mean g| ≤ 6 * exp (-π * (U*V/(U+V))) := by
  have he : effective U V 1 = U*V/(U+V) := by simp [effective]
  simpa only [location,one_mul,add_zero,he,D] using
    convolution_test hu hv (one_ne_zero : (1:ℤ) ≠ 0) 0 (by rwa [he]) hg

end Juntas.Gaussian
