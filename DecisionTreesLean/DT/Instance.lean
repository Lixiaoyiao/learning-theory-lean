import DT.Finite

/-! A non-vacuity test for the full theorem interface. We use one
constant constraint, both truth values, and singleton local scopes.
The ports of the first graph are empty in this test. See the separate
star test for an actual 100-port erasure. -/
namespace DT.Instance
set_option exponentiation.threshold 2048
open Finset
open scoped Classical

def p : Sizes := {
  objects := 2^288
  positions := 300
  alphabet := 2^18
  words := 1
  vertices := 0
  edges := 0
  values := 1
  bits := 0
  predicates := 1 }

def b : Bounds := {
  j := 1
  arity := 0
  H := 2
  K := 64
  loss := p.objects
  missing := 2^304
  cap := 1
  batch := 0
  window := 1 }

def g : Scale := {
  r := 2^298
  q := 1
  faults := 1
  cutoff := 2^17
  exceptional := 0
  rounds := 4
  half := 2^287 }

def graph : Network p.Vtx p.Edge where
  left := Fin.elim0
  right := Fin.elim0
  sep e := Fin.elim0 e
  degree x := Fin.elim0 x
  erased := ∅

def scheme (z : Bool) : Scheme p where
  graph := graph
  scope _ := ∅
  test _ _ := z = true
  depends _ _ _ _ ok := ok
  loc := Fin.elim0
  bit i := Fin.elim0 i
  home := Fin.elim0
  injective := fun i => Fin.elim0 i
  unpack i := Fin.elim0 i
  interpolate x := Fin.elim0 x
  localInterp x := Fin.elim0 x
  defaultWord := ⟨0,by decide⟩
  valid _ _ := True
  nbr _ := ∅
  report _ _ _ := 0
  encode _ _ := ⟨0,by decide⟩
  sets := univ.image (fun x => {x})
  L := 50
  smallList := by decide

variable (z : Bool)

def book : Codebook (scheme z) where
  write _ := Fin.elim0
  readback _ i := Fin.elim0 i
  code _ x := Fin.elim0 x
  pack _ _ := (scheme z).defaultWord
  valid _ _ := trivial
  agree := by
    intro a s x hx y hy
    exact (notMem_empty _ hy).elim
  store _ e := Fin.elim0 e

theorem input : Inputs (scheme z) b := by
  constructor
  · intro r _
    exact lt_of_le_of_lt (card_le_univ _) (by rw [Fintype.card_fin]; decide)
  · intro a h
    have hn : a.Nonempty := by
      apply card_pos.mp
      change (2^288 - a.card)*(50*300+1) ≤ 8*(5*(2^288*300)*1) at h
      omega
    refine ⟨a,Subset.refl _,Nat.sub_le ..,?_⟩
    intro s sa small
    change s.card ≤ 1 at small
    obtain ⟨x,hx⟩ := hn
    by_cases hne : s.Nonempty
    · obtain ⟨y,hy⟩ := hne
      exact ⟨{y},mem_image.mpr ⟨y,mem_univ _,rfl⟩,
        fun i hi => mem_singleton.mpr (card_le_one.mp small i hi y hy),singleton_subset_iff.mpr (sa hy)⟩
    · exact ⟨{x},mem_image.mpr ⟨x,mem_univ _,rfl⟩,
        by rw [not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _,singleton_subset_iff.mpr hx⟩
  · intro c; exact Nat.zero_le _
  · intro s _
    have he (w : Finset p.Edge) : w.card = 0 := Nat.eq_zero_of_le_zero
      (by simpa [Sizes.Edge,p] using card_le_univ w)
    rw [he]; simp
  · decide
  · decide

theorem geometry : (scheme z).Geometry b g where
  positive := by decide
  rpos := by decide
  qpos := by decide
  fpos := by decide
  symm x y := iff_of_false (notMem_empty _) (notMem_empty _)
  loopless x := notMem_empty _
  degree _ := Nat.zero_le _
  distance := by
    refine ⟨∅,Nat.zero_le _,?_⟩
    intro x _ u v _ _ ne
    have heq : u = v := Subsingleton.elim (α := Fin 1) u v
    contradiction
  sparse := by
    intro s _
    have hempty (x : p.Obj) : (scheme z).near x s = ∅ := empty_inter _
    simp [Scheme.internal,hempty]
  prune := by decide
  sample := by decide
  size := by decide
  lost := by decide

noncomputable def testGraph : (scheme z).GraphTest b g := by
  have hle : g.half ≤ (univ : Finset p.Obj).card := by rw [card_univ,Fintype.card_fin]; decide
  let left := Classical.choose (exists_subset_card_eq hle)
  refine {
    left := left
    size := (Classical.choose_spec (exists_subset_card_eq hle)).2
    μ := fun _ _ => 0
    symm := by intros; rfl
    within := by intros; rfl
    contains := fun _ _ h => (notMem_empty _ h).elim
    gain := 1
    η := 0
    gainPos := zero_lt_one
    η0 := le_rfl
    balance := by decide
    address := by decide
    time := by decide
    rounds := ?_
    count := by decide
    room := ?_
    bound := ?_ }
  · change 4 * Real.log ((2:ℕ):ℝ) ≤ ((4:ℕ):ℝ) * 1
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · norm_num [g,b,Scale.degree]
  · intro a F lo _
    have hu : a.card ≤ 1 := by
      apply card_le_one.mpr
      intro x _ y _
      funext i
      exact Subsingleton.elim (α := Fin 1) (x i) (y i)
    omega

def bucket (c : p.Copy) : Fin (3 * 2^252) :=
  ⟨(c.1.val / 2^36) * 3 + c.2.val, by
    have h : c.1.val < 2^288 := c.1.isLt
    have := c.2.isLt
    omega⟩

def inside (a : p.Player) : Fin (2^36) × p.Sym :=
  (⟨a.1.1.val % 2^36, Nat.mod_lt _ (by decide)⟩,a.2)

theorem cap_aux (a b : p.Player) (h : bucket a.1 = bucket b.1) (heq : inside a = inside b) : a = b := by
    rcases a with ⟨⟨x,i⟩,a⟩
    rcases b with ⟨⟨y,j⟩,c⟩
    have he := congrArg Fin.val h
    have eq : (inside ((x,i),a)).1 = (inside ((y,j),c)).1 := congrArg Prod.fst heq
    have rem := congrArg Fin.val eq
    have letters : a = c := congrArg Prod.snd heq
    change (x.val/2^36)*3+i.val = (y.val/2^36)*3+j.val at he
    change x.val%2^36 = y.val%2^36 at rem
    have := i.isLt
    have := j.isLt
    have hx : x = y := Fin.ext (by omega)
    have hj : i = j := Fin.ext (by omega)
    exact Prod.ext (Prod.ext hx hj) letters

private theorem fibreCap {A B D : Type} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq D]
    (f : A → B) (g : A → D) (h : ∀ x y, g x = g y → f x = f y → x = y)
    (k : D) : #{a | g a = k} ≤ Fintype.card B := by
  have hi : Set.InjOn f ↑(univ.filter fun a => g a = k) :=
    fun x hx y hy => h x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [← card_image_iff.mpr hi]
  exact card_le_univ _

theorem cap (k : Fin (3*2^252)) :
    #{a : p.Player | bucket a.1 = k} ≤ (2^18)^3 := by
  apply (fibreCap inside (fun x => bucket x.1) cap_aux k).trans
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  decide

private theorem singAux {A : Type} [Fintype A] [DecidableEq A] (s : Finset A)
    (h : s ∈ univ.image (fun x => {x})) : s.card = 1 := by
  obtain ⟨x,_,he⟩ := mem_image.mp h
  rw [← he,card_singleton]

theorem singleton (e : (scheme z).Pattern) : e.val.1.card = 1 := by
  exact singAux _ e.property.1

def layout : Layout (scheme z) where
  G := 3*2^252
  B := (2^18)^3
  T := 1
  w := 1024
  flag := ⟨0,by decide⟩
  pos := Nat.zero_lt_one
  size := singleton z
  adj _ := ∅
  degree _ := Nat.zero_le _
  connected := by
    intro e a sub ne _
    exact eq_of_subset_of_card_le sub ((singleton z e).le.trans (card_pos.mpr ne))
  bucket := bucket
  capacity := cap
  pick _ _ := 0
  distinct := by
    intro e x hx y hy _
    exact card_le_one.mp (singleton z e).le x hx y hy

theorem parameters : (layout z).Parameters b where
  positions := by decide
  lists := by change 2*50 < 2^18; decide
  scale := by decide
  packing := by
    change 4^32 * ((300+1)*((300+1)*(((2^18+1)^50)+1))) ≤ 2^(1024-1)
    decide
  overhead := by change 6*(36*(1024+1)+1) ≤ 2^18; decide
  buckets := by change 3*2^252*(2^18)^2 ≤ 6*2^288; decide
  groupSize := le_rfl
  locality := by change 1*(2^18)^16 ≤ 2^288; decide
  roots := by change 8*2^288 ≤ 2^(1*300); decide

/-- All hypotheses can hold at once. In particular, the output gap can
distinguish the two choices of the input constraint. -/
theorem both :
    ∃ r : (layout z).Records,
      (layout z).FiniteReduction r b ∧
      (z = true ↔ ∃ t : Tree (layout z).Bit Bool,
        t.leaves ≤ 2^(4*p.P*b.j) ∧
        2^((layout z).width+3) * errors ((layout z).encoding r).target t ≤
          Fintype.card (Cube (layout z).Bit)) := by
  obtain ⟨_,_,r,red⟩ := theorem7 (book z) (input z) (geometry z)
    (testGraph z) (layout z) (parameters z)
  refine ⟨r,red,?_⟩
  rw [← promise_gap _ red (by decide)]
  exact ⟨fun h => ⟨fun _ => false,fun _ => h⟩,
    fun ⟨_,ok⟩ => ok ⟨0,by decide⟩⟩

end DT.Instance
