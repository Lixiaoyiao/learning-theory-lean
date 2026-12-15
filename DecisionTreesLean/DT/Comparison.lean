import DT.Layout
import DT.Cost

/-! Comparison bits have no transitivity assumptions. -/
namespace DT.Layout
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} (u : Layout d) (r : u.Records)

/-- Literal declaring a the winner against b. Self-tests are vacuous. -/
noncomputable def versus (i : p.Pos) (a b : p.Player) : Option (u.Bit × Bool) :=
  if h : rank a < rank b ∧ u.bucket a.1 = u.bucket b.1 then
    some (u.game ⟨(a,b),h⟩ i, true)
  else if h : rank b < rank a ∧ u.bucket b.1 = u.bucket a.1 then
    some (u.game ⟨(b,a),h⟩ i, false)
  else none

def wins (x : Cube u.Bit) (i : p.Pos) (a b : p.Player) : Prop :=
  ∀ k t, u.versus i a b = some (k,t) → x k = t

theorem unique_winner {a b : p.Player} {i : p.Pos} {x : Cube u.Bit}
    (hb : u.bucket a.1 = u.bucket b.1)
    (h : u.wins x i a b) (h' : u.wins x i b a) : a = b := by
  rcases lt_trichotomy (rank a) (rank b) with lt|eq|gt
  · let q : u.Pair := ⟨(a,b),lt,hb⟩
    have h1 := h (u.game q i) true (by simp [versus,q,lt,hb])
    have h2 := h' (u.game q i) false (by simp [versus,q,lt,hb,lt.asymm])
    exact (Bool.false_ne_true (h2.symm.trans h1)).elim
  · exact rank_inj eq
  · let q : u.Pair := ⟨(b,a),gt,hb.symm⟩
    have h1 := h' (u.game q i) true (by simp [versus,q,gt,hb])
    have h2 := h (u.game q i) false (by simp [versus,q,gt,hb,gt.asymm])
    exact (Bool.false_ne_true (h2.symm.trans h1)).elim

theorem wins_of_active {x : Cube u.Bit} {e : d.Pattern} (hx : (u.term r e).holds x)
    {i : p.Pos} {a b : p.Player} (ha : u.active e i a)
    (first : u.active e i b → rank a ≤ rank b) : u.wins x i a b := by
  intro k t ht
  unfold versus at ht
  split at ht
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ht)
    have h0 := u.play r hx (q := ⟨(a,b),h⟩) (i := i) (Or.inl ha)
    simpa [ha] using h0
  · split at ht
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ht)
      have hn : ¬u.active e i b := fun h' => not_le.mpr h.1 (first h')
      have h0 := u.play r hx (q := ⟨(b,a),h⟩) (i := i) (Or.inr ha)
      simpa [hn] using h0
    · contradiction

noncomputable def duel (i : p.Pos) (a b : p.Player) (x : Cube u.Bit) : p.Player :=
  if u.wins x i a b then a else b

theorem duel_cost (i : p.Pos) (a b : p.Player) : Cost 2 (u.duel i a b) := by
  cases h : u.versus i a b with
  | none =>
    apply ((Cost.pure a).weaken (by decide : 1 ≤ 2)).congr
    intro x
    simp [duel,wins,h]
  | some k =>
    obtain ⟨j,t⟩ := k
    apply ((Cost.bit j).map (fun z => if z = t then a else b)).congr
    intro x
    simp [duel,wins,h]

theorem duel_active {x : Cube u.Bit} {e : d.Pattern} (hx : (u.term r e).holds x)
    {i : p.Pos} {a b : p.Player} (hb : u.bucket a.1 = u.bucket b.1)
    (h : u.active e i a ∨ u.active e i b) : u.active e i (u.duel i a b x) := by
  unfold duel
  split
  · rename_i hw
    by_contra hn
    have hl := h.resolve_left hn
    have he := u.unique_winner hb hw (u.wins_of_active r hx hl fun h' => (hn h').elim)
    exact hn (he.symm ▸ hl)
  · rename_i hw
    by_contra hn
    exact hw (u.wins_of_active r hx (h.resolve_right hn) fun h' => (hn h').elim)

end DT.Layout
