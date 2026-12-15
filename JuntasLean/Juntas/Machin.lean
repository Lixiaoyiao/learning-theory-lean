import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! An explicit rational approximation of π used by the finite
Gaussian table. The estimate follows from Machin's identity and
a geometric tail bound for each of the two arctangent series. -/
open Finset Real
namespace Juntas.Numeric

noncomputable def delta (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem delta_eq (n : ℕ) : delta n = 1/2^n := by rw [delta,div_pow,one_pow]
theorem delta_positive (n : ℕ) : 0 < delta n := by unfold delta; positivity

def arcSum (x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range n, (-1)^j * x^(2*j+1) / (2*j+1:ℕ)

theorem arc_error {x : ℚ} (hx : |(x:ℝ)| ≤ 1/2) (n : ℕ) :
    |arctan (x:ℝ) - (arcSum x n:ℝ)| ≤ 2*delta n := by
  let f (j : ℕ) : ℝ := (-1)^j * (x:ℝ)^(2*j+1) / (2*j+1:ℕ)
  have h : HasSum f (arctan (x:ℝ)) :=
    Real.hasSum_arctan (by rw [Real.norm_eq_abs]; linarith)
  have he : (arcSum x n:ℝ) = ∑ j ∈ range n, f j := by
    unfold arcSum f
    push_cast
    rfl
  have hl (j : ℕ) : ‖f j‖ ≤ (1/2:ℝ)^j := by
    simp only [f,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*j+1))]
    refine le_trans (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2*j+1 by omega))) ?_
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    ((1/2:ℝ)^n)
  have ht := ((summable_nat_add_iff n).mpr h.summable).norm
  rw [he,← h.tsum_eq,← h.summable.sum_add_tsum_nat_add n,add_sub_cancel_left,← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm ht) ?_
  refine (ht.tsum_le_tsum (fun i => ?_) hh.summable).trans_eq ?_
  · simpa only [pow_add] using hl (i+n)
  rw [hh.tsum_eq,delta]
  norm_num

def circular (p : ℕ) : ℚ := 16*arcSum 5⁻¹ (p+6) - 4*arcSum 239⁻¹ (p+6)

theorem circular_error (p : ℕ) : |π - (circular p:ℝ)| ≤ delta p := by
  have h₁ := arc_error (x := (5:ℚ)⁻¹) (by norm_num) (p+6)
  have h₂ := arc_error (x := (239:ℚ)⁻¹) (by norm_num) (p+6)
  have hh := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have he : delta (p+6) = delta p / 64 := by rw [delta,delta,pow_add]; ring
  rw [he,abs_le] at h₁ h₂
  unfold circular
  push_cast at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith [delta_positive p]

theorem circular_bounds (p : ℕ) : 0 < (circular p:ℝ) ∧ (circular p:ℝ) ≤ 5 := by
  have he := abs_le.mp (circular_error p)
  have hd : delta p ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  constructor <;> linarith [pi_lt_four,pi_gt_three]

end Juntas.Numeric
