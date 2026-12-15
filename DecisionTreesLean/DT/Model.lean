import DT.Path
import DT.Plans

/-! Finite objects of the reduction. A view contains object words and a
closed partial first-graph table. Entries outside its visible set have no
meaning. A report can encode a tuple when two objects have parallel edges. -/
namespace DT
open Finset
open scoped Classical

structure Sizes where
  objects : ℕ
  positions : ℕ
  alphabet : ℕ
  words : ℕ
  vertices : ℕ
  edges : ℕ
  values : ℕ
  bits : ℕ
  predicates : ℕ

namespace Sizes
variable (p : Sizes)
abbrev Obj := Fin p.objects
abbrev Pos := Fin p.positions
abbrev Sym := Fin p.alphabet
abbrev Word := Fin p.words
abbrev Vtx := Fin p.vertices
abbrev Edge := Fin p.edges
abbrev Value := Fin p.values
abbrev Var := Fin p.bits
abbrev Test := Fin p.predicates
abbrev Marker := p.Obj × p.Pos × p.Sym
abbrev Row := p.Obj → p.Word
abbrev Lists := p.Obj → p.Pos → Finset p.Sym
abbrev Raw := Finset p.Obj × p.Lists
abbrev P := p.objects * p.positions
end Sizes

structure Scheme (p : Sizes) where
  graph : Network p.Vtx p.Edge
  scope : p.Test → Finset p.Var
  test : p.Test → Cube p.Var → Prop
  depends : ∀ c y z, (∀ i ∈ scope c, y i = z i) → test c y → test c z
  loc : p.Var → p.Edge
  bit : p.Var → p.Value → Bool
  home : p.Edge → p.Obj
  injective : Function.Injective home
  unpack : p.Edge → p.Word → p.Value
  interpolate : p.Vtx → Finset p.Edge → (p.Edge → p.Value) → p.Edge → p.Value
  localInterp : ∀ v s a b, (∀ e ∈ s, a e = b e) →
    ∀ e, interpolate v s a e = interpolate v s b e
  defaultWord : p.Word
  valid : p.Obj → p.Word → Prop
  nbr : p.Obj → Finset p.Obj
  report : p.Obj → p.Obj → p.Word → ℕ
  encode : p.Word → p.Pos → p.Sym
  sets : Finset (Finset p.Obj)
  L : ℕ
  smallList : L < p.alphabet

structure View (p : Sizes) where
  row : p.Row
  seen : Finset p.Edge
  data : p.Edge → p.Value

namespace Scheme
variable {p : Sizes} (d : Scheme p)

def Solves (y : Cube p.Var) : Prop := ∀ c, d.test c y

def reads (a : p.Edge → p.Value) : Cube p.Var := fun i => d.bit i (a (d.loc i))

def coherent (s : Finset p.Obj) (u : p.Row) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, y ∈ d.nbr x → d.report x y (u x) = d.report y x (u y)

structure Legal (s : Finset p.Obj) (a : View p) : Prop where
  code : ∀ x ∈ s, d.valid x (a.row x)
  agree : d.coherent s a.row
  stored : ∀ e, d.home e ∈ s → e ∈ a.seen ∧ a.data e = d.unpack e (a.row (d.home e))
  close : ∀ v u, u ⊆ d.graph.star v → u.card = 60 → u ⊆ a.seen →
    ∀ e ∈ d.graph.star v, e ∈ a.seen ∧ a.data e = d.interpolate v u a.data e
  check : ∀ c, (∀ i ∈ d.scope c, d.loc i ∈ a.seen) → d.test c (d.reads a.data)

theorem Legal.restrict {d : Scheme p} {s t : Finset p.Obj} {a : View p}
    (h : d.Legal t a) (sub : s ⊆ t) : d.Legal s a where
  code x hx := h.code x (sub hx)
  agree x hx y hy := h.agree x (sub hx) y (sub hy)
  stored e he := h.stored e (sub he)
  close := h.close
  check := h.check

/-- Agreement of the two closed tables on the support of a plan
propagates through every interpolation of the plan. -/
theorem force {s t : Finset p.Obj} {a b : View p} (ha : d.Legal s a) (hb : d.Legal t b)
    (del : Finset p.Edge) {x n A}
    (plan : (Network.mk d.graph.left d.graph.right d.graph.sep d.graph.degree del).Plan x n A)
    (base : ∀ e ∈ A, e ∈ a.seen ∧ e ∈ b.seen ∧ a.data e = b.data e) :
    ∀ e ∈ d.graph.star x, e ∈ a.seen ∧ e ∈ b.seen ∧ a.data e = b.data e := by
  induction plan with
  | step v z sub sz price use known child ih =>
    have onZ : ∀ i ∈ z, i ∈ a.seen ∧ i ∈ b.seen ∧ a.data i = b.data i := by
      intro i hi
      have h (j) (hj : j ∈ use i) := base j (mem_biUnion.mpr ⟨i, hi, hj⟩)
      by_cases hdel : i ∈ del
      · exact ih i hi hdel h i (d.graph.star_other _ _)
      · exact h i (by rw [(known i hi hdel).2]; exact mem_singleton_self _)
    intro e he
    obtain ⟨hea,ea⟩ := ha.close v z sub sz (fun i hi => (onZ i hi).1) e he
    obtain ⟨heb,eb⟩ := hb.close v z sub sz (fun i hi => (onZ i hi).2.1) e he
    exact ⟨hea,heb, ea.trans ((d.localInterp v z a.data b.data
      (fun i hi => (onZ i hi).2.2) e).trans eb.symm)⟩

def matchesList (r : p.Pos → Finset p.Sym) (w : p.Word) : Prop :=
  3*p.positions ≤ 4 * #{i | d.encode w i ∈ r i}

def admissible (r : p.Pos → Finset p.Sym) : Prop :=
  (∀ i, (r i).card ≤ d.L ∨ r i = univ) ∧
   8 * #{i | r i = univ} ≤ p.positions

def forbidden (a : p.Raw) : Prop :=
  a.1 ∈ d.sets ∧ (∀ x ∈ a.1, d.admissible (a.2 x)) ∧
    (∀ x ∉ a.1, a.2 x = fun _ => ∅) ∧
    ¬ ∃ v, d.Legal a.1 v ∧ ∀ x ∈ a.1, d.matchesList (a.2 x) (v.row x)

abbrev Pattern := {a : p.Raw // d.forbidden a}

def hit (e : d.Pattern) (m : p.Marker) : Prop :=
  m.1 ∈ e.val.1 ∧ m.2.2 ∉ e.val.2 m.1 m.2.1

/-- Omitted true symbols are concentrated at one object. -/
theorem many_hits {v : View p} (hv : d.Legal univ v) (e : d.Pattern) :
    ∃ x ∈ e.val.1, p.positions < 4 * #{i | d.encode (v.row x) i ∉ e.val.2 x i} := by
  by_contra! h
  apply e.property.2.2.2
  refine ⟨v,hv.restrict (subset_univ _),?_⟩
  intro x hx
  have hc := card_filter_add_card_filter_not (s := (univ : Finset p.Pos))
    (fun i => d.encode (v.row x) i ∈ e.val.2 x i)
  rw [card_univ, Fintype.card_fin] at hc
  specialize h x hx
  unfold matchesList
  omega

end Scheme
end DT
