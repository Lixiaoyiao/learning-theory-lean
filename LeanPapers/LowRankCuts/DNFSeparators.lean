import LeanPapers.LowRankCuts.Halfspaces

/-! Structural ingredients of Propositions E.1 and E.2. -/

namespace LeanPapers.LowRankCuts

noncomputable section

/-- Across a cut, a DNF consists of left-only, right-only, and crossing terms. -/
def dnfCut {X Y T : Type*} (leftOnly : X → Prop) (rightOnly : Y → Prop)
    (leftPiece : T → X → Prop) (rightPiece : T → Y → Prop) : Matrix X Y ℝ := by
  classical
  exact fun x y => if leftOnly x ∨ rightOnly y ∨
    (∃ t, leftPiece t x ∧ rightPiece t y) then 1 else -1

/-- A supplied (b)-bit prefix separator gives exact cut rank at most (1+2^b). -/
theorem dnfCut_separator_rank {X Y T : Type*} [Fintype X] [Fintype Y] {b : ℕ}
    (leftOnly : X → Prop) (rightOnly : Y → Prop)
    (leftPiece : T → X → Prop) (rightPiece : T → Y → Prop)
    (separator : X → Cube (Fin b))
    (hsep : ∀ x x', separator x = separator x' →
      ∀ t, leftPiece t x ↔ leftPiece t x') :
    cutRank (dnfCut leftOnly rightOnly leftPiece rightPiece) ≤ 1 + 2 ^ b := by
  classical
  let C := dnfCut leftOnly rightOnly leftPiece rightPiece
  let key (x : X) : Option (Cube (Fin b)) := if leftOnly x then none else some (separator x)
  let reps : Matrix (Option (Cube (Fin b))) Y ℝ := fun k y =>
    match k with
    | none => 1
    | some v => if h : ∃ x, ¬leftOnly x ∧ separator x = v then C h.choose y else 0
  have heq : C = fun x y => reps (key x) y := by
    ext x y
    by_cases hl : leftOnly x
    · simp [C, key, reps, dnfCut, hl]
    · have hx : ∃ x', ¬leftOnly x' ∧ separator x' = separator x := ⟨x, hl, rfl⟩
      have hr : C hx.choose y = C x y := by
        have hsame : (∃ t, leftPiece t hx.choose ∧ rightPiece t y) ↔
            (∃ t, leftPiece t x ∧ rightPiece t y) := by
          simp_rw [hsep hx.choose x hx.choose_spec.2]
        simp [C, dnfCut, hl, hx.choose_spec.1, hsame]
      simp only [key, if_neg hl, reps, dif_pos hx]
      exact hr.symm
  change cutRank C ≤ _
  rw [heq]
  simpa [Fintype.card_option, Fintype.card_fun, add_comm] using cutRank_lookup key reps

def unblockedTerm {Ω : Type*} (term : ℕ → Ω → Prop) (blockers : ℕ → Finset ℕ)
    (i : ℕ) (z : Ω) : Prop :=
  term i z ∧ ∀ j ∈ blockers i, ¬term j z

/-- The first satisfied term has no satisfied earlier blockers. -/
theorem exists_unblockedTerm_iff {Ω : Type*} (term : ℕ → Ω → Prop)
    (blockers : ℕ → Finset ℕ) (s : ℕ)
    (hearlier : ∀ i j, j ∈ blockers i → j < i) (z : Ω) :
    (∃ i < s, unblockedTerm term blockers i z) ↔ ∃ i < s, term i z := by
  classical
  constructor
  · rintro ⟨i, hi, ht, _⟩
    exact ⟨i, hi, ht⟩
  · intro h
    let i := Nat.find h
    have hi : i < s ∧ term i z := Nat.find_spec h
    refine ⟨i, hi.1, hi.2, ?_⟩
    intro j hj hb
    have hj' := hearlier i j hj
    exact Nat.find_min h hj' ⟨hj'.trans hi.1, hb⟩

end

end LeanPapers.LowRankCuts
