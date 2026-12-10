import Mathlib.Analysis.SpecificLimits.Normed

/-! From the circle experiment's one-task and product estimates to the
fixed-marginal separation ratio at `n+1` tasks. -/

open Filter
open scoped Topology

namespace LeanPapers.DirectSums.Risk.StandardCircle

private theorem ratio_le_of_circle_bounds {single product c v w : ℝ} (hc : 0 < c)
    (hv : 0 < v) (hw : 0 < w) (n : ℕ)
    (hSingle : c*((n+1 : ℕ)*v*w^n) ≤ single)
    (hProduct : product ≤ (n+1 : ℕ)*v*w^n+(n+1 : ℕ)*w^(n+1)) :
    product / ((n+1 : ℕ)*single) ≤ (1+w/v)/(c*(n+1 : ℕ)) := by
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  have hSinglePos : 0 < single := (show 0 < c*(N*v*w^n) by positivity).trans_le hSingle
  apply (div_le_iff₀ (mul_pos hN hSinglePos)).mpr
  have hA : 0 ≤ (1+w/v)/(c*N) := by positivity
  calc
    product ≤ N*v*w^n+N*w^(n+1) := hProduct
    _ = ((1+w/v)/(c*N))*(N*(c*(N*v*w^n))) := by
      rw [pow_succ]
      field_simp
    _ ≤ ((1+w/v)/(c*N))*(N*single) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSingle hN.le) hA

/-- With a fixed circle input law and uniformly matching one-task bounds,
the product risk divided by the capped sum of marginal risks tends to zero. -/
theorem circle_ratio_eventually_lt {c v w : ℝ} (hc : 0 < c) (hv : 0 < v) (hw : 0 < w) (hw₁ : w < 1)
    (single product : ℕ → ℝ)
    (hSingleL : ∀ n, c*((n+1 : ℕ)*v*w^n) ≤ single n)
    (hSingleU : ∀ n, single n ≤ (n+1 : ℕ)*v*w^n+w^(n+1))
    (hProduct : ∀ n, product n ≤ (n+1 : ℕ)*v*w^n+(n+1 : ℕ)*w^(n+1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, product n / min 1 ((n+1 : ℕ)*single n) < ε := by
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hw.le hw₁
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ)*w^n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hw.le hw₁
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hw.le hw₁
  have hScale : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)*(((n+1 : ℕ) : ℝ)*v*w^n+w^(n+1))) atTop (𝓝 0) := by
    have h := ((h₂.const_mul v).add (h₁.const_mul (2*v+w))).add (h₀.const_mul (v+w))
    simp only [mul_zero,zero_add] at h
    refine h.congr (fun n => ?_)
    push_cast
    rw [pow_succ]
    ring
  have hSmall := (tendsto_order.mp hScale).2 1 zero_lt_one
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+w/v)/(ε*c))
  filter_upwards [hSmall,eventually_ge_atTop k] with n hn hk'
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  have hCap : N*single n ≤ 1 := (mul_le_mul_of_nonneg_left (hSingleU n) hN.le).trans hn.le
  rw [min_eq_right hCap]
  refine (ratio_le_of_circle_bounds hc hv hw n (hSingleL n) (hProduct n)).trans_lt ?_
  apply (div_lt_iff₀ (mul_pos hc hN)).mpr
  have hnk : (k : ℝ) ≤ N := by
    change (k : ℝ) ≤ ((n+1 : ℕ) : ℝ)
    exact_mod_cast hk'.trans (Nat.le_succ n)
  have he := (div_lt_iff₀ (mul_pos hε hc)).mp (hk.trans_le hnk)
  linarith only [he]

end LeanPapers.DirectSums.Risk.StandardCircle
