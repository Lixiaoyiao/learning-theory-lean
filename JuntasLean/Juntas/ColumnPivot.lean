import Juntas.EliminateColumn

/-! A nonzero pivot removes precisely one independent column.
A zero column detects a genuine rank defect. -/
open Finset
namespace Juntas.Decoding.Gauss
variable {K N D : Type} [Field K] [DecidableEq K] [Fintype N] [DecidableEq N]
    {S : Finset N} {A : N → D → K} {i : N} {d : D}

theorem preserve (hi : i ∉ S) (ha : A i d ≠ 0) :
    IndependentOn K A (insert i S) ↔ IndependentOn K (proj (A i) d ∘ A) S := by
  constructor
  · intro h x hx he
    have he' : applyRows (proj (A i) d ∘ A) x = proj (A i) d 0 := he.trans (map_zero _).symm
    have hy := h _ (larger hx i _) (backsolve he')
    funext j
    by_cases hj : i = j
    · subst j
      exact outside hx hi
    have hh := congrFun hy j
    rwa [other_at hj] at hh
  intro h x hx he
  have hy : addAt x i (-x i) = 0 :=
    h _ (smaller hx) ((project_delete ha x).trans (by rw [he,map_zero]))
  have hz := act_add A x i (-x i)
  rw [hy,he,zero_add,show applyRows A (0 : N → K) = 0 by simp [applyRows]] at hz
  have ht : x i = 0 := by
    have hh := congrFun hz d
    change 0 = -x i * A i d at hh
    exact neg_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right ha)
  funext j
  by_cases hj : i = j
  · subst j; exact ht
  have hh := congrFun hy j
  rwa [other_at hj] at hh

theorem nonzero_column (h : IndependentOn K A (insert i S)) : A i ≠ 0 := by
  intro ha
  have hz : support (0 : N → K) ⊆ S := by simp [support]
  have he := h (addAt 0 i 1) (larger hz i 1) (by rw [act_add,ha]; simp [applyRows])
  have hh := congrFun he i
  simp [same_at] at hh

variable {order : List D}

def pick (order : List D) (v : D → K) := order.find? fun j => v j != 0

theorem pick_none {v : D → K} (hc : ∀ j, j ∈ order) (h : pick order v = none) : v = 0 := by
  funext j
  simpa using (List.find?_eq_none.mp h j (hc j))

theorem pick_some {v : D → K} (h : pick order v = some d) : v d ≠ 0 := by
  simpa using List.find?_some h

end Juntas.Decoding.Gauss
