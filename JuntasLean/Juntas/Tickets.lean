import Juntas.GridLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Sampling a grid table by successive comparisons. This construction
does not require a table of length equal to the common denominator.
One comparison and at most one subtraction are used for each entry. -/
open Finset
namespace Juntas.Sampling
variable {X : Type} (n : X → ℕ) (fallback : X)

def lookup : List X → ℕ → X
  | [], _ => fallback
  | x :: xs, k => if k < n x then x else lookup xs (k-n x)

def comparisons : List X → ℕ → ℕ
  | [], _ => 0
  | x :: xs, k => 1 + if k < n x then 0 else comparisons xs (k-n x)

theorem comparisons_le (xs : List X) (k : ℕ) :
    comparisons n xs k ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [comparisons]
  | cons x xs ih =>
    rw [comparisons,List.length_cons]
    have := ih (k-n x)
    split <;> omega

theorem lookup_weight (xs : List X) (g : X → ℝ) :
    (∑ i ∈ range (xs.map n).sum, g (lookup n fallback xs i)) =
      (xs.map (fun x => (n x:ℝ)*g x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,sum_range_add]
    congr 1
    · have he (i : ℕ) (hi : i ∈ range (n x)) :
          g (lookup n fallback (x::xs) i) = g x := by rw [lookup,if_pos (mem_range.mp hi)]
      rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul]
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) ih
    rw [lookup,if_neg (by omega),Nat.add_sub_cancel_left]

noncomputable section
open scoped Classical
variable [Fintype X] {B : ℕ}

theorem lookup_law [NeZero B] (μ : Law X)
    (h : ∀ x, μ.w x = n x/(B:ℝ)) :
    (Law.uniform (Fin B)).map (fun i => lookup n fallback univ.toList i.val) = μ := by
  have ht : (univ.toList.map n).sum = B := by
    rw [sum_map_toList]
    have he := μ.total
    simp_rw [h] at he
    rw [← sum_div,div_eq_iff (by exact_mod_cast NeZero.ne B : (B:ℝ) ≠ 0),one_mul] at he
    exact_mod_cast he
  apply Law.ext_mean
  intro f
  have he := lookup_weight n fallback univ.toList f
  rw [ht,sum_map_toList] at he
  rw [Law.mean_map,Law.mean_uniform,avg,Fintype.card_fin,Law.mean]
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (lookup n fallback univ.toList i)) B] at he
  rw [he,sum_div]
  exact sum_congr rfl fun x _ => by rw [h,div_mul_eq_mul_div]

theorem sampler {μ : Law X} [NeZero B] (h : Grid B μ) :
    ∃ n : X → ℕ, (∀ x, n x ≤ B) ∧
      (∀ k, comparisons n univ.toList k ≤ Fintype.card X) ∧
      (Law.uniform (Fin B)).map (fun i => lookup n fallback univ.toList i.val) = μ := by
  choose t ht he using h.num (NeZero.pos B)
  refine ⟨t,ht,fun k => by simpa using comparisons_le t univ.toList k,lookup_law t fallback μ ?_⟩
  exact fun x => (eq_div_iff (by exact_mod_cast NeZero.ne B : (B:ℝ) ≠ 0)).mpr (he x)

end
end Juntas.Sampling
