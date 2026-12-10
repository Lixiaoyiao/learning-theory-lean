import LeanPapers.DirectSums.Risk.Finite
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Finite binary testing, using a direct Hellinger-affinity argument. -/

open scoped BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Ω : Type*} [Fintype Ω]

def affinity (p q : Law Ω) : ℝ := ∑ ω, Real.sqrt (p.mass ω * q.mass ω)

def overlap (p q : Law Ω) : ℝ := ∑ ω, min (p.mass ω) (q.mass ω)

theorem affinity_nonneg (p q : Law Ω) : 0 ≤ affinity p q :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

theorem affinity_sq_le_two_overlap (p q : Law Ω) : affinity p q ^ 2 ≤ 2 * overlap p q := by
  have hcs : affinity p q ^ 2 ≤ overlap p q * (∑ ω, max (p.mass ω) (q.mass ω)) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun i _ => le_min (p.mass_nonneg i) (q.mass_nonneg i)
    · exact fun i _ => (p.mass_nonneg i).trans (le_max_left _ _)
    · intro i _
      exact (Real.sq_sqrt (mul_nonneg (p.mass_nonneg i) (q.mass_nonneg i))).trans
        (min_mul_max _ _).symm
  have hmax : (∑ ω, max (p.mass ω) (q.mass ω)) ≤ 2 := by
    calc
      _ ≤ ∑ ω, (p.mass ω + q.mass ω) := Finset.sum_le_sum fun i _ =>
        max_le (le_add_of_nonneg_right (q.mass_nonneg i)) (le_add_of_nonneg_left (p.mass_nonneg i))
      _ = 2 := by rw [Finset.sum_add_distrib, p.sum_mass, q.sum_mass]; norm_num
  rw [mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_left hmax (Finset.sum_nonneg fun i _ =>
    le_min (p.mass_nonneg i) (q.mass_nonneg i)))

theorem affinity_iid (p q : Law Ω) (n : ℕ) :
    affinity (Law.pi (fun _ : Fin n => p)) (Law.pi (fun _ : Fin n => q)) = affinity p q ^ n := by
  unfold affinity
  simp only [Law.pi, ← Finset.prod_mul_distrib]
  have hpq (s : Fin n → Ω) : Real.sqrt (∏ i, p.mass (s i) * q.mass (s i)) =
      ∏ i, Real.sqrt (p.mass (s i) * q.mass (s i)) :=
    Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (p.mass_nonneg (s i)) (q.mass_nonneg (s i)))
  simp_rw [hpq]
  rw [Law.sum_pointwise_prod (fun _ : Fin n => fun ω => Real.sqrt (p.mass ω * q.mass ω))]
  simp

/-- The error sum of a binary test is at least the common mass of the two laws. -/
theorem overlap_le_error_sum (p q : Law Ω) (test : Ω → Bool) :
    overlap p q ≤ p.expect (fun ω => if test ω then 0 else 1) +
      q.expect (fun ω => if test ω then 1 else 0) := by
  simp only [overlap, Law.expect, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  cases test ω <;> simp

/-- A test on `n` independent draws cannot have small error under both laws when their
single-observation Hellinger affinity is high. -/
theorem iid_error_sum_lower (p q : Law Ω) (n : ℕ) (test : (Fin n → Ω) → Bool) :
    (affinity p q ^ n) ^ 2 / 2 ≤
      (Law.pi (fun _ : Fin n => p)).expect (fun ω => if test ω then 0 else 1) +
      (Law.pi (fun _ : Fin n => q)).expect (fun ω => if test ω then 1 else 0) := by
  have hcs := affinity_sq_le_two_overlap (Law.pi (fun _ : Fin n => p)) (Law.pi (fun _ : Fin n => q))
  rw [affinity_iid] at hcs
  exact (by linarith : (affinity p q ^ n) ^ 2 / 2 ≤
    overlap (Law.pi (fun _ : Fin n => p)) (Law.pi (fun _ : Fin n => q))).trans
      (overlap_le_error_sum _ _ test)

end LeanPapers.DirectSums.Risk
