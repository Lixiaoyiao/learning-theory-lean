import LeanPapers.LowRankCuts.Basic

/-! The exact set of truth tables compatible with an adaptive query record. -/

namespace LeanPapers.LowRankCuts

namespace AdaptiveTable

variable {Ω : Type*}

/-- A query either returns a value from the fixed branch or reads a table entry.
The previous answers are supplied in reverse chronological order. -/
abbrev QueryRule (Ω : Type*) := List Bool → Bool ⊕ Ω

def answer (table : Cube Ω) : Bool ⊕ Ω → Bool := Sum.elim id table

def history (next : QueryRule Ω) (table : Cube Ω) : ℕ → List Bool
  | 0 => []
  | q+1 => let h := history next table q; answer table (next h) :: h

def seen [DecidableEq Ω] (next : QueryRule Ω) (table : Cube Ω) : ℕ → Finset Ω
  | 0 => ∅
  | q+1 =>
    match next (history next table q) with
    | .inl _ => seen next table q
    | .inr x => insert x (seen next table q)

theorem seen_card_le [DecidableEq Ω] (next : QueryRule Ω) (table : Cube Ω) (q : ℕ) :
    (seen next table q).card ≤ q := by
  induction q with
  | zero => simp [seen]
  | succ q ih =>
    unfold seen
    split
    · exact ih.trans (Nat.le_succ _)
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

/-- A fixed record constrains precisely the table entries it read. This also
handles repeated queries and answers that came from the fixed branch. -/
theorem history_eq_iff_agree_seen [DecidableEq Ω] (next : QueryRule Ω) (table table' : Cube Ω) (q : ℕ) :
    history next table' q = history next table q ↔
      ∀ x ∈ seen next table q, table' x = table x := by
  induction q with
  | zero => simp [history,seen]
  | succ q ih =>
    simp only [history,List.cons.injEq]
    cases h : next (history next table q) with
    | inl b =>
      simp only [seen,h]
      constructor
      · exact fun hh => ih.mp hh.2
      · intro ha
        have he := ih.mpr ha
        refine ⟨?_,he⟩
        simp [he,h,answer]
    | inr y =>
      simp only [seen,h]
      constructor
      · intro hh x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hh.2,h] at hh
          exact hh.1
        · exact ih.mp hh.2 x hx
      · intro ha
        have he := ih.mpr (fun x hx => ha x (Finset.mem_insert_of_mem hx))
        refine ⟨?_,he⟩
        rw [he,h]
        exact ha y (Finset.mem_insert_self _ _)

def complete [DecidableEq Ω] (table : Cube Ω) (U : Finset Ω)
    (fresh : Cube {x : Ω // x ∉ U}) (x : Ω) : Bool :=
  if h : x ∈ U then table x else fresh ⟨x,h⟩

/-- Uniformly selecting a table given a fixed record is equivalent to
independently filling precisely its unseen entries. -/
def completionEquiv [DecidableEq Ω] (next : QueryRule Ω) (table : Cube Ω) (q : ℕ) :
    Cube {x : Ω // x ∉ seen next table q} ≃ {g : Cube Ω // history next g q = history next table q} where
  toFun fresh := ⟨complete table (seen next table q) fresh,(history_eq_iff_agree_seen next table _ q).2
    (fun x hx => dif_pos hx)⟩
  invFun g x := g.val x.val
  left_inv fresh := funext (fun x => dif_neg x.property)
  right_inv g := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ seen next table q
    · exact (dif_pos hx).trans (((history_eq_iff_agree_seen next table g.val q).1 g.property x hx).symm)
    · exact dif_neg hx

end AdaptiveTable

end LeanPapers.LowRankCuts
