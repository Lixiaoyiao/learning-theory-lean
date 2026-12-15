import Juntas.TrialSets

/-! Recover the full unknown matrix after deleting columns. Uniqueness
on the true support suffices, and follows from any one clean trial. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K N L J O Y : Type} [Field K] [DecidableEq K] [Fintype K]
    [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L] [Fintype J]
    [AddCommGroup Y] [Module K Y] {m t w : ℕ} {Z : N → L → K}

omit [Fintype K] [DecidableEq L] in
theorem Covers.nonzero {H : J → L → K} (hc : Covers H w) : NonzeroRows H := by
  intro i he
  obtain ⟨v,_,_,h⟩ := hc i
  simp [imageVector,he,applyRows] at h

omit [Fintype K] [DecidableEq L] in
theorem solve_independent {A : N → Y} {S : Finset N} (ha : IndependentOn K A S)
    (he : active Z ⊆ S) :
    solveOn A (syndromeMatrix A Z) (active Z) = Z := by
  refine solveOn_eq ?_ ⟨fun i hi => by simpa using hi,rfl⟩
  exact fun x hx => ha x (hx.trans he)

def trialSolution (A : N → Y) (U : Draws N m t) (B : L → Y) : N → L → K :=
  solveOn A B (collect (K := K) A U B)

theorem trials_exact {A : N → Y} {U : Draws N m t} (ht : 0 < t)
    (ha : AllIndependent A Z U) (hh : Reached Z U) :
    trialSolution A U (syndromeMatrix A Z) = Z := by
  rw [trialSolution,collected _ _ ha hh]
  exact solve_independent (ha ⟨0,ht⟩) subset_union_right

end Juntas.Decoding
