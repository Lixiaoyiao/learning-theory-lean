import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-! Finite discrete learning experiments and whole-vector loss. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

/-- A probability mass function on a finite type, with real-valued masses. -/
@[ext] structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  mass_nonneg : ∀ a, 0 ≤ mass a
  sum_mass : ∑ a, mass a = 1

namespace Law

variable {α β : Type*} [Fintype α] [Fintype β]

def expect (p : Law α) (f : α → ℝ) : ℝ := ∑ a, p.mass a * f a

theorem expect_nonneg (p : Law α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ p.expect f := by
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (p.mass_nonneg a) (hf a))

theorem expect_mono (p : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    p.expect f ≤ p.expect g := by
  exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (p.mass_nonneg a))

@[simp] theorem expect_const (p : Law α) (c : ℝ) : p.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, p.sum_mass, one_mul]

theorem expect_le_one (p : Law α) (f : α → ℝ) (hf : ∀ a, f a ≤ 1) : p.expect f ≤ 1 := by
  simpa using p.expect_mono (g := fun _ => 1) hf

theorem expect_sum {ι : Type*} [Fintype ι] (p : Law α) (f : ι → α → ℝ) :
    p.expect (fun a => ∑ i, f i a) = ∑ i, p.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Independent pair. -/
def prod (p : Law α) (q : Law β) : Law (α × β) :=
  ⟨fun z => p.mass z.1 * q.mass z.2,
    fun z => mul_nonneg (p.mass_nonneg z.1) (q.mass_nonneg z.2), by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, q.sum_mass, mul_one]
      exact p.sum_mass⟩

noncomputable def point (a : α) : Law α := by
  classical
  refine ⟨fun b => if b = a then 1 else 0, ?_, by simp⟩
  intro b
  change 0 ≤ (if b = a then (1 : ℝ) else 0)
  split <;> simp

@[simp] theorem expect_point (a : α) (f : α → ℝ) : (point a).expect f = f a := by
  classical
  simp [expect, point, ite_mul]

noncomputable def map (p : Law α) (f : α → β) : Law β := by
  classical
  refine ⟨fun b => ∑ a, if f a = b then p.mass a else 0, ?_, ?_⟩
  · intro b
    exact Finset.sum_nonneg (fun a _ => by split <;> simp [p.mass_nonneg])
  · rw [Finset.sum_comm]
    simpa [eq_comm] using p.sum_mass

@[simp] theorem expect_map (p : Law α) (f : α → β) (g : β → ℝ) :
    (p.map f).expect g = p.expect (g ∘ f) := by
  classical
  simp only [expect, map, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [eq_comm]

section Pi

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

theorem sum_pointwise_prod (f : ∀ i, A i → ℝ) :
    (∑ a : ∀ i, A i, ∏ i, f i (a i)) = ∏ i, ∑ x, f i x := by
  classical
  exact (Fintype.prod_sum (fun i => f i)).symm

/-- Independent product, including repeated samples drawn from one law. -/
noncomputable def pi (p : ∀ i, Law (A i)) : Law (∀ i, A i) := by
  classical
  refine ⟨fun a => ∏ i, (p i).mass (a i), ?_, ?_⟩
  · intro a
    exact Finset.prod_nonneg fun i _ => (p i).mass_nonneg (a i)
  · rw [sum_pointwise_prod]
    simp only [sum_mass, Finset.prod_const_one]

theorem expect_pi (p : ∀ i, Law (A i)) (f : ∀ i, A i → ℝ) :
    (pi p).expect (fun a => ∏ i, f i (a i)) = ∏ i, (p i).expect (f i) := by
  classical
  simp only [expect, pi, ← Finset.prod_mul_distrib]
  exact sum_pointwise_prod (fun i a => (p i).mass a * f i a)

theorem map_pi {B : ι → Type*} [∀ i, Fintype (B i)] (p : ∀ i, Law (A i))
    (f : ∀ i, A i → B i) :
    (pi p).map (fun a i => f i (a i)) = pi (fun i => (p i).map (f i)) := by
  classical
  ext b
  simp only [map, pi]
  rw [← sum_pointwise_prod]
  exact Finset.sum_congr rfl (fun _ _ => by rw [Fintype.prod_ite_zero]; simp [funext_iff])

end Pi

end Law

/-- The paper's prediction error indicator over the reals. -/
noncomputable def error {Y : Type*} (y z : Y) : ℝ := by
  classical
  exact if y = z then 0 else 1

theorem error_nonneg {Y : Type*} (y z : Y) : 0 ≤ error y z := by
  classical
  simp [error, apply_ite]

theorem error_le_one {Y : Type*} (y z : Y) : error y z ≤ 1 := by
  classical
  unfold error
  split <;> simp

/-- Pointwise union bound for the paper's whole-vector 0–1 loss. -/
theorem error_pi_le_sum {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (y z : ∀ i, Y i) : error y z ≤ ∑ i, error (y i) (z i) := by
  classical
  by_cases he : y = z
  · simp [he, error]
  · have bad : ∃ i, y i ≠ z i := by
      by_contra! hc
      exact he (funext hc)
    obtain ⟨i, hi⟩ := bad
    simpa [error, he, hi] using
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => error_nonneg (y j) (z j))
        (Finset.mem_univ i))

/-- Expected whole-vector loss is at most the sum of the marginal losses.
The finite law may have arbitrary dependence between its coordinates. -/
theorem expected_error_pi_le_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {Y : ι → Type*} (p : Law Ω) (predict target : Ω → ∀ i, Y i) :
    p.expect (fun a => error (predict a) (target a)) ≤
      ∑ i, p.expect (fun a => error (predict a i) (target a i)) := by
  classical
  refine (p.expect_mono (fun a => error_pi_le_sum (predict a) (target a))).trans_eq ?_
  simp only [Law.expect, Finset.mul_sum]
  rw [Finset.sum_comm]

end LeanPapers.DirectSums.Risk
