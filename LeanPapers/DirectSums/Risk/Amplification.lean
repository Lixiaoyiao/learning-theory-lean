import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Algebraic implications of the statistical estimates in Appendix B. -/

noncomputable section

namespace LeanPapers.DirectSums.Risk

/-- The log-free agnostic rate expression for finite dimensions. -/
def agnosticEnvelope (n d v : ℝ) : ℝ := min 1 (d / n + Real.sqrt (v / n))

/-- Product dimension estimates scale the agnostic risk envelope by at most `2 * r`. -/
theorem agnosticEnvelope_product_le {n d v r dProduct vProduct : ℝ}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hds : dProduct ≤ 2 * r * d) (hnat : vProduct ≤ r * v) :
    agnosticEnvelope n dProduct vProduct ≤ 2 * r * agnosticEnvelope n d v := by
  have hr₀ : 0 ≤ r := by linarith
  have hsqrt_r : Real.sqrt r ≤ r := (Real.sqrt_le_left hr₀).mpr (by nlinarith)
  have hsqrt : Real.sqrt (vProduct / n) ≤ r * Real.sqrt (v / n) := by
    calc
      _ ≤ Real.sqrt ((r * v) / n) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnat hn.le)
      _ = Real.sqrt r * Real.sqrt (v / n) := by rw [mul_div_assoc, Real.sqrt_mul hr₀]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt_r (Real.sqrt_nonneg _)
  have hdiv : dProduct / n ≤ 2 * r * (d / n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hds hn.le
  unfold agnosticEnvelope
  by_cases h : d / n + Real.sqrt (v / n) ≤ 1
  · rw [min_eq_right h]
    have hm : 0 ≤ r * Real.sqrt (v / n) := mul_nonneg hr₀ (Real.sqrt_nonneg _)
    exact (min_le_right _ _).trans (by nlinarith)
  · rw [min_eq_left (le_of_not_ge h), mul_one]
    exact (min_le_left _ _).trans (by linarith)

/-- Sharp amplification upper comparison, assuming the statistical and dimension estimates
used in Appendix B. This is the scalar deduction after those estimates are available. -/
theorem agnosticAmplification_upper_of_estimates
    {n d v r dProduct vProduct e eProduct c C : ℝ}
    (hn : 0 < n) (hr : 1 ≤ r) (hc : 0 < c) (hC : 0 ≤ C)
    (hds : dProduct ≤ 2 * r * d) (hnat : vProduct ≤ r * v)
    (he : c * agnosticEnvelope n d v ≤ e) (hbase : c / Real.sqrt n ≤ e)
    (hproduct : eProduct ≤ C * agnosticEnvelope n dProduct vProduct) (hunit : eProduct ≤ 1) :
    eProduct / e ≤ max (2 * C / c) (1 / c) * min r (Real.sqrt n) := by
  have hn' : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have he₀ : 0 < e := (div_pos hc hn').trans_le hbase
  have hfirst : eProduct / e ≤ (2 * C / c) * r := by
    apply (div_le_iff₀ he₀).2
    calc
      eProduct ≤ C * (2 * r * agnosticEnvelope n d v) := hproduct.trans
        (mul_le_mul_of_nonneg_left (agnosticEnvelope_product_le hn hr hds hnat) hC)
      _ ≤ C * (2 * r * (e / c)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).2 (by simpa [mul_comm] using he)) (by positivity)) hC
      _ = _ := by ring
  have hsecond : eProduct / e ≤ (1 / c) * Real.sqrt n := by
    apply (div_le_iff₀ he₀).2
    have hmul : c ≤ e * Real.sqrt n := (div_le_iff₀ hn').1 hbase
    apply hunit.trans
    calc
      1 = c / c := (div_self (ne_of_gt hc)).symm
      _ ≤ (e * Real.sqrt n) / c := div_le_div_of_nonneg_right hmul hc.le
      _ = _ := by ring
  by_cases h : r ≤ Real.sqrt n
  · rw [min_eq_left h]
    exact hfirst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · rw [min_eq_right (le_of_not_ge h)]
    exact hsecond.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le)

/-- Sharp amplification lower comparison from a class satisfying the two estimates in the
extremal construction of Appendix B. -/
theorem agnosticAmplification_lower_of_estimates {n r e eProduct c C : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (he : 0 < e) (hc : 0 ≤ c) (hC : 0 < C)
    (hbase : e ≤ C / Real.sqrt n) (hproduct : c * min 1 (r / Real.sqrt n) ≤ eProduct) :
    (c / C) * min r (Real.sqrt n) ≤ eProduct / e := by
  have hn' : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hcoef : 0 ≤ (c / C) * min r (Real.sqrt n) :=
    mul_nonneg (div_nonneg hc hC.le) (le_min hr hn'.le)
  apply (le_div_iff₀ he).2
  refine (mul_le_mul_of_nonneg_left hbase hcoef).trans ?_
  refine le_trans ?_ hproduct
  by_cases h : r ≤ Real.sqrt n
  · rw [min_eq_left h, min_eq_right ((div_le_one₀ hn').2 h)]
    apply le_of_eq
    field_simp
  · have h' : Real.sqrt n ≤ r := le_of_not_ge h
    rw [min_eq_right h', min_eq_left ((one_le_div₀ hn').2 h')]
    apply le_of_eq
    field_simp

end LeanPapers.DirectSums.Risk
