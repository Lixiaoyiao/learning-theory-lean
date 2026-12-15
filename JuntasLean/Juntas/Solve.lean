import Juntas.ColumnIndependence
import Juntas.DecodeTarget

/-! Search verification and uniqueness. An arbitrary consistent linear
solution is enough on a proposed support, even if other guesses fail. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K N L G : Type} [Field K] [DecidableEq K]
  [Fintype N] [DecidableEq N] [Fintype L]
  [AddCommGroup G] [Module K G]

def syndromeMatrix (A : N → G) (Z : N → L → K) (l : L) :=
  applyRows A (fun i => Z i l)

def Checks (A : N → G) (B : L → G) (k : ℕ) (Z : N → L → K) :=
  (active Z).card = k ∧ syndromeMatrix A Z = B

theorem unique_sparse {A : N → G} {Z Z' : N → L → K} {k : ℕ}
    (ha : NoRelation K A (2*k))
    (hz : (active Z).card ≤ k) (hz' : (active Z').card ≤ k)
    (he : syndromeMatrix A Z = syndromeMatrix A Z') : Z = Z' := by
  funext j l
  let v i := Z i l - Z' i l
  have hh : support v ⊆ active Z ∪ active Z' := by
    intro i hi
    by_contra hn
    have hx : Z i = 0 ∧ Z' i = 0 := by simpa using hn
    have h₀ := support_mem.mp hi
    simp [v,hx.1,hx.2] at h₀
  have hs : (support v).card ≤ 2*k :=
    (card_le_card hh).trans ((card_union_le _ _).trans (by omega))
  have hzero : applyRows A v = 0 := by
    have hl := congrFun he l
    unfold syndromeMatrix applyRows at hl
    simp only [applyRows,v,sub_smul,sum_sub_distrib,hl,sub_self]
  exact sub_eq_zero.mp (congrFun (ha v hs hzero) j)

def SolveOn (A : N → G) (B : L → G) (S : Finset N) (Z : N → L → K) :=
  (∀ i, i ∉ S → Z i = 0) ∧ syndromeMatrix A Z = B

def solveOn (A : N → G) (B : L → G) (S : Finset N) : N → L → K :=
  if h : IndependentOn K A S ∧ ∃ Z : N → L → K, SolveOn A B S Z
  then h.2.choose else 0

omit [Fintype L] in
theorem solveOn_eq {A : N → G} {B : L → G} {S : Finset N} {Z : N → L → K}
    (h : IndependentOn K A S) (hz : SolveOn A B S Z) : solveOn A B S = Z := by
  have he : IndependentOn K A S ∧ ∃ Z' : N → L → K, SolveOn A B S Z' := ⟨h,Z,hz⟩
  rw [solveOn,dif_pos he]
  obtain ⟨h₁,h₂⟩ := he.2.choose_spec
  funext i l
  have hs {R : N → L → K} (hx : ∀ j ∉ S, R j = 0) :
      support (fun j => R j l) ⊆ S := by
    intro j hj
    by_contra hn
    exact support_mem.mp hj (congrFun (hx j hn) l)
  exact congrFun (h.unique (hs h₁) (hs hz.1) (congrFun (h₂.trans hz.2.symm) l)) i

theorem solve_exact {A : N → G} {Z : N → L → K} {k : ℕ}
    (ha : NoRelation K A (2*k)) (hz : (active Z).card ≤ k) :
    solveOn A (syndromeMatrix A Z) (active Z) = Z := by
  apply solveOn_eq
  · exact fun x hx => ha x ((card_le_card hx).trans (by omega))
  exact ⟨fun i hi => by simpa using hi,rfl⟩

def verify (A : N → G) (B : L → G) (k : ℕ) (S : Finset N) : Option (N → L → K) :=
  let Z : N → L → K := solveOn A B S
  if Checks A B k Z then some Z else none

theorem verify_accept {A : N → G} {Z : N → L → K} {k : ℕ}
    (ha : NoRelation K A (2*k)) (hz : (active Z).card = k) :
    verify A (syndromeMatrix A Z) k (active Z) = some Z := by
  simp [verify,solve_exact ha hz.le,Checks,hz]

theorem verify_sound {A : N → G} {Z Z' : N → L → K} {k : ℕ}
    (ha : NoRelation K A (2*k)) (hz : (active Z).card = k)
    {S : Finset N} (h : verify A (syndromeMatrix A Z) k S = some Z') : Z' = Z := by
  unfold verify at h
  dsimp only at h
  split at h
  · rename_i hc
    have he := Option.some.inj h
    subst Z'
    exact unique_sparse ha hc.1.le hz.le hc.2
  contradiction

def firstValid (A : N → G) (B : L → G) (k : ℕ) :
    List (Option (N → L → K)) → Option (N → L → K)
  | [] => none
  | none :: xs => firstValid A B k xs
  | some z :: xs => if Checks A B k z then some z else firstValid A B k xs

theorem first_exact {A : N → G} {Z : N → L → K} {k : ℕ}
    (ha : NoRelation K A (2*k)) (hz : (active Z).card = k)
    (xs : List (Option (N → L → K))) (h : some Z ∈ xs) :
    firstValid A (syndromeMatrix A Z) k xs = some Z := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases x with
    | none =>
      rw [firstValid]
      exact ih (by simpa using h)
    | some z =>
      rw [firstValid]
      split
      · rename_i hc
        exact congrArg some (unique_sparse ha hc.1.le hz.le hc.2)
      rename_i hn
      apply ih
      rcases List.mem_cons.mp h with he|he
      · obtain rfl := Option.some.inj he
        exact (hn ⟨hz,rfl⟩).elim
      exact he

def validated {ι : Type} [Fintype ι] (A : N → G) (B : L → G) (k : ℕ)
    (p : ι → Option (N → L → K)) : Option (N → L → K) :=
  firstValid A B k (univ.toList.map p)

theorem validated_exact {ι : Type} [Fintype ι] {A : N → G} {Z : N → L → K} {k : ℕ}
    (ha : NoRelation K A (2*k)) (hz : (active Z).card = k) (p : ι → Option (N → L → K))
    (h : ∃ i, p i = some Z) : validated A (syndromeMatrix A Z) k p = some Z := by
  obtain ⟨i,hi⟩ := h
  exact first_exact ha hz _ (List.mem_map.mpr ⟨i,by simp,hi⟩)

end Juntas.Decoding
