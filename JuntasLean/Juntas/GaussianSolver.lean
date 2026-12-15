import Juntas.EliminateMatrix

/-! A rank-revealing linear solver with O(|S|) pivot stages.
The algorithm takes explicit ordered lists for scanning the rows
and the proposed support. It agrees with the decoder even on bad
guesses and singular matrices, where the decoder may reject. -/
open Finset
namespace Juntas.Decoding.Gauss
variable {K N D L : Type} [Field K] [DecidableEq K] [Fintype N] [DecidableEq N]
    {A : N → D → K} {B : L → D → K} {S : Finset N}
    {Z : N → L → K} {i : N} {d : D}
variable [Fintype D] [Fintype L]

def solve (order : List D) : List N → (N → D → K) → (L → D → K) → Option (N → L → K)
  | [], _, B => if B = 0 then some 0 else none
  | i :: s, A, B =>
    match pick order (A i) with
    | none => none
    | some d =>
      let P := proj (A i) d
      (solve order s (P ∘ A) (P ∘ B)).map (restore A B i d)

omit [Fintype D] [Fintype L] [DecidableEq N] in
theorem independent_nil :
    IndependentOn K A ∅ := by
  intro x hx _
  funext i
  exact outside hx (notMem_empty _)

def answer (A : N → D → K) (B : L → D → K) (S : Finset N) :
    Option (N → L → K) → Prop
  | none => ¬ (IndependentOn K A S ∧ ∃ Z : N → L → K, SolveOn A B S Z)
  | some z => IndependentOn K A S ∧ SolveOn A B S z

variable {order : List D}

theorem specification (hc : ∀ j, j ∈ order) (s : List N) (hs : s.Nodup)
    (A : N → D → K) (B : L → D → K) :
    answer A B s.toFinset (solve order s A B) := by
  induction s generalizing A B with
  | nil =>
    rw [solve,List.toFinset_nil]
    split
    · exact ⟨independent_nil,empty_valid ‹B = 0›⟩
    rename_i hb
    rintro ⟨_,Z,hZ⟩
    exact hb (empty_rhs hZ)
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    have hi' : i ∉ s.toFinset := by simpa using hi
    rw [solve,List.toFinset_cons]
    cases he : pick order (A i) with
    | none =>
      rintro ⟨hr,_⟩
      exact nonzero_column hr (pick_none hc he)
    | some d =>
      have ha := pick_some he
      have hn := preserve (A := A) hi' ha
      have h := ih hs (proj (A i) d ∘ A) (proj (A i) d ∘ B)
      dsimp only
      cases ht : solve order s (proj (A i) d ∘ A) (proj (A i) d ∘ B) with
      | none =>
        rw [ht] at h
        rintro ⟨hr,Z,hZ⟩
        exact h ⟨hn.mp hr,_,trim_valid ha hZ⟩
      | some z =>
        rw [ht] at h
        exact ⟨hn.mpr h.1,restore_valid h.2⟩

theorem implements (hc : ∀ j, j ∈ order) (s : List N) (hs : s.Nodup)
    (A : N → D → K) (B : L → D → K) :
    (solve order s A B).getD 0 = (solveOn A B s.toFinset : N → L → K) := by
  have he := specification hc s hs A B
  cases h : solve order s A B with
  | none =>
    rw [h] at he
    rw [solveOn,dif_neg he]
    rfl
  | some z =>
    rw [h] at he
    exact (solveOn_eq he.1 he.2).symm

theorem implementation (A : N → D → K) (B : L → D → K) (S : Finset N) :
    (solve univ.toList S.toList A B).getD 0 = (solveOn A B S : N → L → K) := by
  simpa only [toList_toFinset] using implements (order := univ.toList)
    (by simp) S.toList S.nodup_toList A B

end Juntas.Decoding.Gauss
