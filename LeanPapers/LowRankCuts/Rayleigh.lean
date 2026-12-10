import Mathlib.Algebra.BigOperators.Field
import LeanPapers.LowRankCuts.Basic

/-!
A one-sided bound for discarded directions after rotation. A trace argument
controls the discarded diagonal entries, so no eigenvalue comparison lemma
is needed for this step.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

variable {I : Type*} [Fintype I]

def euclideanQuadratic (M : Matrix I I ℝ) (u : I → ℝ) : ℝ :=
  ∑ p : I × I, M p.1 p.2 * (u p.1 * u p.2)

def frobeniusSquared (M : Matrix I I ℝ) : ℝ := ∑ p : I × I, M p.1 p.2 ^ 2

def frobenius (M : Matrix I I ℝ) : ℝ := Real.sqrt (frobeniusSquared M)

theorem square_frobenius (M : Matrix I I ℝ) : frobenius M ^ 2 = frobeniusSquared M :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_quadratic_le_frobenius (M : Matrix I I ℝ) (u : I → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) : |euclideanQuadratic M u| ≤ frobenius M := by
  have hSq : (∑ p : I × I, (u p.1 * u p.2) ^ 2) = 1 := by
    simp_rw [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum]
    rw [hu]
    norm_num
    exact hu
  have hnon : 0 ≤ frobenius M := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) hnon).mp
  rw [sq_abs, square_frobenius]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun p : I × I => M p.1 p.2) (fun p : I × I => u p.1 * u p.2)
  rw [hSq, mul_one] at h
  exact h

theorem abs_matrix_entry_le_frobenius (M : Matrix I I ℝ) (i j : I) :
    |M i j| ≤ frobenius M := by
  have hnon : 0 ≤ frobenius M := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) hnon).mp
  rw [sq_abs, square_frobenius]
  exact Finset.single_le_sum (f := fun p : I × I => M p.1 p.2 ^ 2)
    (fun p _ => sq_nonneg (M p.1 p.2)) (Finset.mem_univ (i, j))

theorem quadratic_sub (A B : Matrix I I ℝ) (u : I → ℝ) :
    euclideanQuadratic (A - B) u = euclideanQuadratic A u - euclideanQuadratic B u := by
  simp only [euclideanQuadratic, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem quadratic_diagonal [DecidableEq I] (d u : I → ℝ) :
    euclideanQuadratic (Matrix.diagonal d) u = ∑ i, d i * u i ^ 2 := by
  unfold euclideanQuadratic
  rw [Fintype.sum_prod_type]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, pow_two]

theorem discarded_diagonal_le [DecidableEq I] {actual estimate : I → ℝ}
    (retain : Finset I) {i : I} (hi : i ∉ retain) {e : ℝ}
    (hnon : ∀ j, 0 ≤ actual j) (htrace : ∑ j, actual j ≤ 1)
    (hclose : ∀ j, estimate j - e ≤ actual j)
    (htop : ∀ j ∈ retain, estimate i ≤ estimate j) :
    estimate i ≤ 1 / ((retain.card : ℝ) + 1) + e := by
  have h := calc
      ((retain.card : ℝ) + 1) * (estimate i - e) =
          ∑ _j ∈ insert i retain, (estimate i - e) := by
        simp [Finset.card_insert_of_notMem hi, nsmul_eq_mul]
        ring
      _ ≤ ∑ j ∈ insert i retain, actual j := by
        apply Finset.sum_le_sum
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hr
        · exact hclose _
        · linarith [htop j hr, hclose j]
      _ ≤ ∑ j, actual j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun j _ _ => hnon j)
      _ ≤ 1 := htrace
  have hpos : 0 < (retain.card : ℝ) + 1 := by positivity
  have hb := (le_div_iff₀ hpos).mpr (show
    (estimate i - e) * ((retain.card : ℝ) + 1) ≤ 1 by simpa [mul_comm] using h)
  linarith

/-- Bounds the true discarded covariance form after the estimated matrix has
been rotated. The hypothesis on retained coordinates expresses the top-K
diagonal choice. Both error terms are Frobenius bounds. -/
theorem discarded_covariance_quadratic_le [DecidableEq I] (C Ĉ : Matrix I I ℝ)
    (retain : Finset I) (u : I → ℝ) {e η : ℝ}
    (hC : ∀ i, 0 ≤ C i i) (htrace : ∑ i, C i i ≤ 1)
    (hclose : frobenius (C - Ĉ) ≤ e)
    (hoff : frobenius (Ĉ - Matrix.diagonal (fun i => Ĉ i i)) ≤ η)
    (htop : ∀ i ∉ retain, ∀ j ∈ retain, Ĉ i i ≤ Ĉ j j)
    (hu : ∑ i, u i ^ 2 = 1) (hkill : ∀ i ∈ retain, u i = 0) :
    euclideanQuadratic C u ≤ 1 / ((retain.card : ℝ) + 1) + 2 * e + η := by
  have hd (i : I) : Ĉ i i - e ≤ C i i := by
    have h := (abs_matrix_entry_le_frobenius (C - Ĉ) i i).trans hclose
    have hn := (abs_le.mp h).1
    simp only [Matrix.sub_apply] at hn
    linarith
  have hb : ∑ i, Ĉ i i * u i ^ 2 ≤ 1 / ((retain.card : ℝ) + 1) + e := by
    let bound : ℝ := 1 / ((retain.card : ℝ) + 1) + e
    calc
      _ ≤ ∑ i, bound * u i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : i ∈ retain
        · rw [hkill i h]
          norm_num
        · exact mul_le_mul_of_nonneg_right
            (discarded_diagonal_le (estimate := fun j => Ĉ j j) retain h hC htrace hd (htop i h))
            (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, hu, mul_one]
  have h1 := (abs_quadratic_le_frobenius (C - Ĉ) u hu).trans hclose
  have h2 := (abs_quadratic_le_frobenius (Ĉ - Matrix.diagonal (fun i => Ĉ i i)) u hu).trans hoff
  rw [quadratic_sub] at h1 h2
  rw [quadratic_diagonal] at h2
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]

theorem quadratic_le_of_unit_bound (M : Matrix I I ℝ) (retain : Finset I) {L : ℝ}
    (hunit : ∀ v : I → ℝ, (∑ i, v i ^ 2) = 1 →
      (∀ i ∈ retain, v i = 0) → euclideanQuadratic M v ≤ L)
    (w : I → ℝ) (hkill : ∀ i ∈ retain, w i = 0) :
    euclideanQuadratic M w ≤ L * (∑ i, w i ^ 2) := by
  let s : ℝ := ∑ i, w i ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => sq_nonneg (w i))
  rcases hs.eq_or_lt with h|h
  · have hz (i : I) : w i = 0 := by
      have hi : w i ^ 2 ≤ s := Finset.single_le_sum (f := fun j => w j ^ 2)
        (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
      have hsq : w i ^ 2 = 0 := le_antisymm (by rwa [← h] at hi) (sq_nonneg _)
      exact eq_zero_of_pow_eq_zero hsq
    simp [euclideanQuadratic, hz]
  · let t : ℝ := Real.sqrt s
    let v (i : I) : ℝ := w i / t
    have ht : t ^ 2 = s := Real.sq_sqrt hs
    have hnorm : (∑ i, v i ^ 2) = 1 := by
      simp_rw [v, div_pow, ht]
      rw [← Finset.sum_div]
      exact div_self h.ne'
    have hv (i : I) (hi : i ∈ retain) : v i = 0 := by simp [v, hkill i hi]
    have hform := hunit v hnorm hv
    have hq : euclideanQuadratic M v = euclideanQuadratic M w / s := by
      unfold euclideanQuadratic
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = M p.1 p.2 * (w p.1 * w p.2) / t ^ 2 := by unfold v; ring
        _ = _ := by rw [ht]
    rw [hq] at hform
    exact (div_le_iff₀ h).mp hform

/-- The statement about an absolute complementary operator norm on p. 13
cannot hold for arbitrary symmetric estimates. This is an exactly diagonal
matrix, with top index 0 and discarded basis direction 1. -/
theorem discarded_operator_norm_counterexample :
    let d : Fin 2 → ℝ := fun i => if i = 0 then 1 / 2 else -1 / 2
    let A := Matrix.diagonal d
    let u : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
    A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 ≤ A 0 0 ∧ u 0 = 0 ∧
      (∑ i, u i ^ 2) = 1 ∧ |euclideanQuadratic A u| > A 1 1 + 2 * (1 / 100) := by
  dsimp only
  rw [quadratic_diagonal]
  norm_num [Fin.sum_univ_succ]

end

end LeanPapers.LowRankCuts
