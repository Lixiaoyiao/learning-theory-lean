import LeanPapers.DirectSums.Graph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Logarithmic graph-dimension upper bounds in Theorem 4.1. -/

namespace LeanPapers.DirectSums
open scoped BigOperators

private theorem scaled_binomial_sum (m d : ℕ) (z : ℝ) (hz : 0 < z) (h₁ : z ≤ 1) :
    z^d * (∑ j ∈ Finset.Iic d, (m.choose j : ℝ)) ≤ (1+z)^m := by
  classical
  rw [Finset.mul_sum]
  let S := Finset.Iic d ∩ Finset.range (m+1)
  have hzero :
      (∑ j ∈ Finset.Iic d, z^j * (m.choose j : ℝ)) =
        ∑ j ∈ S, z^j * (m.choose j : ℝ) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hjs
    have hbad : m < j := by
      by_contra hh
      exact hjs (Finset.mem_inter.mpr ⟨hj, Finset.mem_range.mpr (by omega)⟩)
    simp [Nat.choose_eq_zero_of_lt hbad]
  calc
    _ ≤ ∑ j ∈ Finset.Iic d, z^j * (m.choose j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hz.le h₁ (Finset.mem_Iic.mp hj)) (by positivity)
    _ = ∑ j ∈ S, z^j * (m.choose j : ℝ) := hzero
    _ ≤ ∑ j ∈ Finset.range (m+1), z^j * (m.choose j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; positivity)
    _ = (1+z)^m := by simp [add_comm (1 : ℝ) z, add_pow]

private theorem log_binomial_sum (m d : ℕ) {z : ℝ} (hz : 0 < z) (h₁ : z ≤ 1) :
    Real.log (∑ j ∈ Finset.Iic d, (m.choose j : ℝ)) ≤
      (m : ℝ) * Real.log (1+z) - (d : ℝ) * Real.log z := by
  let s := ∑ j ∈ Finset.Iic d, (m.choose j : ℝ)
  have hs : 0 < s := by
    have h : (m.choose 0 : ℝ) ≤ s :=
      Finset.single_le_sum (f := fun j => (m.choose j : ℝ)) (fun _ _ => by positivity) (Finset.mem_Iic.mpr (Nat.zero_le d))
    simp only [Nat.choose_zero_right, Nat.cast_one] at h
    linarith
  have h := Real.log_le_log (mul_pos (pow_pos hz _) hs) (scaled_binomial_sum m d z hz h₁)
  change Real.log (z^d * s) ≤ Real.log ((1+z)^m) at h
  rw [Real.log_mul (pow_ne_zero _ hz.ne') hs.ne', Real.log_pow, Real.log_pow] at h
  linarith

/-- A quantitative form of the graph product upper bound, with the sum of
the heterogeneous marginal graph dimensions. -/
theorem graph_product_log_bound {r : ℕ} {A B : Fin r → Type*}
    {F : ∀ i, Set (A i → B i)} {d : Fin r → ℕ}
    (hr : 0 < r) (hd : ∀ i, HasGraphDim (F i) (d i))
    {m : ℕ} {x : Fin m → (∀ i, A i)} (h : GraphShatters (natProduct F) x) :
    (m : ℝ) ≤ 4 * (∑ i, (d i : ℝ)) * Real.log (4 * (r : ℝ)) := by
  let c := 4 * (r : ℝ)
  let z := c⁻¹
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hr)
  have hc : 0 < c := by dsimp [c]; positivity
  have hz : 0 < z := inv_pos.mpr hc
  have hz₁ : z ≤ 1 := inv_le_one_of_one_le₀ (by dsimp [c]; linarith)
  let Q (i : Fin r) : ℝ := ∑ j ∈ Finset.Iic (d i), (m.choose j : ℝ)
  have hQ (i : Fin r) : 0 < Q i := by
    have hq : (m.choose 0 : ℝ) ≤ Q i :=
      Finset.single_le_sum (f := fun j => (m.choose j : ℝ)) (fun _ _ => by positivity) (Finset.mem_Iic.mpr (Nat.zero_le (d i)))
    simp only [Nat.choose_zero_right, Nat.cast_one] at hq
    linarith
  have hcount : (2 : ℝ)^m ≤ ∏ i, Q i := by
    change (2 : ℝ)^m ≤ ∏ i : Fin r, ∑ j ∈ Finset.Iic (d i), (m.choose j : ℝ)
    exact_mod_cast (graph_product_sauer_bound hd h)
  have hLog := Real.log_le_log (by positivity : (0 : ℝ) < 2^m) hcount
  rw [Real.log_pow, Real.log_prod (fun i _ => (hQ i).ne')] at hLog
  have hsum : (∑ i, Real.log (Q i)) ≤
      (r : ℝ) * (m : ℝ) * Real.log (1+z) + (∑ i, (d i : ℝ)) * Real.log c := by
    calc
      _ ≤ ∑ i : Fin r, ((m : ℝ) * Real.log (1+z) - (d i : ℝ) * Real.log z) :=
        Finset.sum_le_sum (fun i _ => log_binomial_sum m (d i) hz hz₁)
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        simp [z, Real.log_inv, mul_assoc, Finset.sum_mul]
  have hlogz : Real.log (1+z) ≤ z := by
    have h₀ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+z)
    linarith
  have hscalar : (r : ℝ) * (m : ℝ) * z = (m : ℝ)/4 := by
    dsimp [z, c]
    have hr₀ : (r : ℝ) ≠ 0 := by positivity
    field_simp
  have hu : (r : ℝ) * (m : ℝ) * Real.log (1+z) ≤ (m : ℝ)/4 :=
    (mul_le_mul_of_nonneg_left hlogz (by positivity)).trans_eq hscalar
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h₀ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h₀ ⊢
    exact h₀
  have hlo := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ m)
  have hf := hLog.trans hsum
  change (m : ℝ) ≤ 4 * (∑ i, (d i : ℝ)) * Real.log c
  linarith

end LeanPapers.DirectSums


