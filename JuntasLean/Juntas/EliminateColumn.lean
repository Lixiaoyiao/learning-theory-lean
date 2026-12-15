import Juntas.ColumnIndependence
import Mathlib.LinearAlgebra.Pi

/-! One pivot step for a rectangular system over an arbitrary field.
At each stage the row index set stays fixed. -/
open Finset
namespace Juntas.Decoding.Gauss

variable {K N D : Type} [Field K] [DecidableEq K] [Fintype N] [DecidableEq N]
    {S : Finset N} {x : N → K} {A : N → D → K} {i : N} {d : D}

def proj (a : D → K) (d : D) : (D → K) →ₗ[K] (D → K) where
  toFun x := x - (x d / a d) • a
  map_add' x y := by simp only [Pi.add_apply,add_div,add_smul]; abel
  map_smul' r x := by simp [smul_sub,smul_smul,mul_div_assoc]

def addAt (x : N → K) (i : N) (a : K) (j : N) := x j + if i = j then a else 0

omit [DecidableEq K] [Fintype N] in
theorem same_at (x : N → K) (a : K) :
    addAt x i a i = x i + a := by simp [addAt]

omit [DecidableEq K] [Fintype N] in
theorem other_at {j : N} (h : i ≠ j) (x : N → K) (a : K) :
    addAt x i a j = x j := by simp [addAt,h]

omit [DecidableEq K] in
theorem act_add (A : N → D → K) (x : N → K) (i : N) (a : K) :
    applyRows A (addAt x i a) = applyRows A x + a • A i := by
  simp [applyRows,addAt,add_smul,sum_add_distrib,ite_smul]

omit [DecidableEq N] in
theorem outside (hx : support x ⊆ S) (hi : i ∉ S) : x i = 0 :=
  by_contradiction fun hn => hi (hx (support_mem.mpr hn))

theorem smaller (hx : support x ⊆ insert i S) :
    support (addAt x i (-x i)) ⊆ S := by
  intro j hj
  by_cases hij : i = j
  · subst j; simp [same_at] at hj
  rw [support_mem,other_at hij] at hj
  exact (mem_insert.mp (hx (support_mem.mpr hj))).resolve_left (Ne.symm hij)

theorem larger (hx : support x ⊆ S) (i : N) (a : K) :
    support (addAt x i a) ⊆ insert i S := by
  intro j hj
  by_cases hij : i = j
  · exact mem_insert.mpr (.inl hij.symm)
  rw [support_mem,other_at hij] at hj
  exact mem_insert_of_mem (hx (support_mem.mpr hj))

omit [DecidableEq K] [DecidableEq N] in
theorem projected (x : N → K) :
    applyRows (proj (A i) d ∘ A) x = proj (A i) d (applyRows A x) := by
  simp [applyRows,map_sum]

omit [DecidableEq K] [Fintype N] [DecidableEq N] in
theorem axis (ha : A i d ≠ 0) : proj (A i) d (A i) = 0 := by
  change A i - (A i d / A i d) • A i = 0
  rw [div_self ha,one_smul,sub_self]

omit [DecidableEq K] in
theorem project_delete (ha : A i d ≠ 0) (x : N → K) :
    applyRows (proj (A i) d ∘ A) (addAt x i (-x i)) =
      proj (A i) d (applyRows A x) := by
  rw [act_add,Function.comp_apply,axis ha,smul_zero,add_zero,projected]

omit [DecidableEq K] in
theorem backsolve {b : D → K}
    (hx : applyRows (proj (A i) d ∘ A) x = proj (A i) d b) :
    applyRows A (addAt x i ((b - applyRows A x) d / A i d)) = b := by
  have h : proj (A i) d (b-applyRows A x) = 0 := by
    rw [map_sub,← projected,← hx,sub_self]
  change b-applyRows A x-((b-applyRows A x) d / A i d) • A i = 0 at h
  rw [act_add,← sub_eq_zero.mp h]
  abel

end Juntas.Decoding.Gauss
