import DT.Model

/-! The three bucket copies and the literal encoding of forbidden patterns.
A comparison is a single bit shared by both players. -/
namespace DT
open Finset
open scoped Classical
namespace Sizes
variable (p : Sizes)
abbrev Copy := p.Obj × Fin 3
abbrev Player := p.Copy × p.Sym
abbrev Label := Finset p.Copy × (p.Pos → Finset p.Sym)
abbrev Fields := Finset p.Copy × Option p.Pos × Option p.Pos × Finset p.Sym
end Sizes

variable {p : Sizes} {d : Scheme p}

/-- Inputs from the connecting graph, the three partitions, and the bucket
assignment. Connectivity is stated by closure under outgoing neighbors. -/
structure Layout (d : Scheme p) where
  G : ℕ
  B : ℕ
  T : ℕ
  w : ℕ
  flag : Fin w
  pos : 0 < T
  size : ∀ e : d.Pattern, e.val.1.card = T
  adj : p.Obj → Finset p.Obj
  degree : ∀ x, (adj x).card ≤ 32
  connected : ∀ e : d.Pattern, ∀ a ⊆ e.val.1, a.Nonempty →
    (∀ x ∈ a, ∀ y ∈ e.val.1, y ∈ adj x → y ∈ a) → a = e.val.1
  bucket : p.Copy → Fin G
  capacity : ∀ b, #{a : p.Player | bucket a.1 = b} ≤ B
  pick : d.Pattern → p.Obj → Fin 3
  distinct : ∀ e, ∀ x ∈ e.val.1, ∀ y ∈ e.val.1,
    bucket (x,pick e x) = bucket (y,pick e y) → x = y

namespace Layout
variable (u : Layout d)
abbrev places (e : d.Pattern) := e.val.1

def chosen (e : d.Pattern) (x : p.Obj) : p.Copy := (x,u.pick e x)

def members (e : d.Pattern) := e.val.1.image (u.chosen e)

def links (e : d.Pattern) (x : p.Obj) :=
  (e.val.1 ∩ u.adj x).image (u.chosen e)

def label (e : d.Pattern) (c : p.Copy) : p.Label := (u.links e c.1, e.val.2 c.1)

def ordinary (e : d.Pattern) (x : p.Obj) : Finset p.Pos :=
  univ.filter (fun i => e.val.2 x i ≠ univ)

def first (s : Finset p.Pos) : Option p.Pos :=
  if h : s.Nonempty then some (s.min' h) else none

def after (s : Finset p.Pos) (i : p.Pos) := first (s.filter fun j => i < j)

def fields (e : d.Pattern) (x : p.Obj) (i : p.Pos) : p.Fields :=
  (u.links e x, first (ordinary e x), after (ordinary e x) i, e.val.2 x i)

/-- Finite packing of the flag, neighbor choices, two position fields
and an ordinary list. Injectivity is only needed for a fixed object. -/
structure Records where
  code : d.Pattern → p.Obj → p.Pos → Fin u.w → Bool
  flagOne : ∀ e x i, code e x i u.flag = true
  parse : ∀ e f x i, i ∈ ordinary e x → i ∈ ordinary f x →
    code e x i = code f x i → u.fields e x i = u.fields f x i

def group (b : Fin u.G) : Finset p.Player := univ.filter fun a => u.bucket a.1 = b

noncomputable def rank (a : p.Player) : ℕ := (Fintype.equivFin p.Player a).val

theorem rank_inj : Function.Injective (rank (p := p)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

abbrev Pair := {ab : p.Player × p.Player //
  rank ab.1 < rank ab.2 ∧ u.bucket ab.1.1 = u.bucket ab.2.1}

abbrev Bit := (p.Player × p.Pos × Fin u.w) ⊕ (u.Pair × p.Pos)

def register (a : p.Player) (i : p.Pos) (j : Fin u.w) : u.Bit := Sum.inl (a,i,j)
def game (q : u.Pair) (i : p.Pos) : u.Bit := Sum.inr (q,i)

def active (e : d.Pattern) (i : p.Pos) (a : p.Player) : Prop :=
  a.1 ∈ u.members e ∧ a.2 ∉ e.val.2 a.1.1 i

def marker (a : p.Player) (i : p.Pos) : p.Marker := (a.1.1,i,a.2)

def charge : u.Bit → Bool → p.Marker
  | .inl (a,i,_), _ => marker a i
  | .inr (q,i), b => if b then marker q.val.2 i else marker q.val.1 i

def constrained (e : d.Pattern) : u.Bit → Prop
  | .inl (a,i,_) => u.active e i a
  | .inr (q,i) => u.active e i q.val.1 ∨ u.active e i q.val.2

variable (r : u.Records)

/-- The smaller player wins if both are active. -/
noncomputable def word (e : d.Pattern) : Cube u.Bit
  | .inl (a,i,j) => r.code e a.1.1 i j
  | .inr (q,i) => decide (u.active e i q.val.1)

noncomputable def term (e : d.Pattern) : Term u.Bit :=
  ⟨univ.filter (u.constrained e), u.word r e⟩

@[simp] theorem mem_members {e : d.Pattern} {c : p.Copy} :
    c ∈ u.members e ↔ c.1 ∈ e.val.1 ∧ c.2 = u.pick e c.1 := by
  rcases c with ⟨x,j⟩
  simp [members,chosen,eq_comm]

@[simp] theorem chosen_mem (e : d.Pattern) {x : p.Obj} :
    u.chosen e x ∈ u.members e ↔ x ∈ e.val.1 := by simp [chosen]

theorem active_hit {e : d.Pattern} {i a} (h : u.active e i a) :
    d.hit e (marker a i) := ⟨(u.mem_members.mp h.1).1,h.2⟩

noncomputable def encoding : Encoding u.Bit d.Pattern p.Marker where
  term := u.term r
  hit := d.hit
  charge := u.charge
  conflict := by
    intro e j hj b hb
    have h : u.constrained e j := (mem_filter.mp hj).2
    change b ≠ u.word r e j at hb
    match j with
    | .inl (a,i,_) => exact u.active_hit (show u.active e i a from h)
    | .inr (q,i) =>
      change u.active e i q.val.1 ∨ u.active e i q.val.2 at h
      change b ≠ decide (u.active e i q.val.1) at hb
      cases b
      · exact u.active_hit (show u.active e i q.val.1 by simpa using hb)
      · exact u.active_hit (h.resolve_left (by simpa using hb))

theorem read_register {e : d.Pattern} {x : Cube u.Bit} (hx : (u.term r e).holds x)
    {i a} (h : u.active e i a) (j : Fin u.w) :
    x (u.register a i j) = r.code e a.1.1 i j :=
  hx _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem play {e : d.Pattern} {x : Cube u.Bit} (hx : (u.term r e).holds x)
    {i} {q : u.Pair} (h : u.active e i q.val.1 ∨ u.active e i q.val.2) :
    x (u.game q i) = decide (u.active e i q.val.1) :=
  hx _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem one_copy {e : d.Pattern} {a b : p.Copy} (ha : a ∈ u.members e)
    (hb : b ∈ u.members e) (eq : u.bucket a = u.bucket b) : a = b := by
  rcases a with ⟨x,k⟩
  rcases b with ⟨y,l⟩
  obtain ⟨hx,hk⟩ := u.mem_members.mp ha
  obtain ⟨hy,hl⟩ := u.mem_members.mp hb
  change k = u.pick e x at hk
  change l = u.pick e y at hl
  subst k l
  rw [u.distinct e x hx y hy eq]

end Layout
end DT
