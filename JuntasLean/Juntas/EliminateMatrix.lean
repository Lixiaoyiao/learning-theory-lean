import Juntas.Solve
import Juntas.ColumnPivot

/-! Multiple right hand sides, and verification of reconstructed
row matrices. The cost of one pivot is at most one row search, one
projection per column and per right hand side, and one inner product
per right hand side for back substitution. -/
open Finset
namespace Juntas.Decoding.Gauss
variable {K N D L : Type} [Field K] [DecidableEq K] [Fintype N] [DecidableEq N]
    {A : N → D → K} {B : L → D → K} {S : Finset N}
    {Z : N → L → K} {i : N} {d : D}

def trim (i : N) (Z : N → L → K) (j : N) (l : L) :=
  addAt (fun j => Z j l) i (-Z i l) j

def restore (A : N → D → K) (B : L → D → K) (i : N) (d : D)
    (Z : N → L → K) (j : N) (l : L) :=
  addAt (fun j => Z j l) i ((B l - applyRows A (fun r => Z r l)) d / A i d) j

omit [DecidableEq K] in
theorem trim_valid (ha : A i d ≠ 0) (hz : SolveOn A B (insert i S) Z) :
    SolveOn (proj (A i) d ∘ A) (proj (A i) d ∘ B) S (trim i Z) := by
  constructor
  · intro j hj
    funext l
    by_cases hh : i = j
    · subst j
      simp [trim,same_at]
    rw [trim,other_at hh,hz.1 j (by simpa [Ne.symm hh] using hj)]
  funext l
  have he := project_delete ha (fun j => Z j l)
  exact he.trans (congrArg (proj (A i) d) (congrFun hz.2 l))

omit [DecidableEq K] in
theorem restore_valid (hz : SolveOn (proj (A i) d ∘ A) (proj (A i) d ∘ B) S Z) :
    SolveOn A B (insert i S) (restore A B i d Z) := by
  constructor
  · intro j hj
    have h := not_or.mp (mt mem_insert.mpr hj)
    funext l
    rw [restore,other_at (Ne.symm h.1),hz.1 j h.2]
  funext l
  exact backsolve (x := fun r => Z r l) (A := A) (i := i) (d := d) (b := B l)
    (congrFun hz.2 l)

omit [DecidableEq K] [DecidableEq N] in
theorem empty_rhs (h : SolveOn A B ∅ Z) : B = 0 := by
  have he : Z = 0 := funext fun i => h.1 i (notMem_empty _)
  rw [← h.2,he]
  funext l
  simp [syndromeMatrix,applyRows]

omit [DecidableEq K] [DecidableEq N] in
theorem empty_valid (h : B = 0) : SolveOn (K := K) A B ∅ 0 := by
  refine ⟨fun _ _ => rfl,?_⟩
  rw [h]
  funext l
  simp [syndromeMatrix,applyRows]

end Juntas.Decoding.Gauss
