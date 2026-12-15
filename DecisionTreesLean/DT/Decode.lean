import DT.Lists
import DT.Batch

/-! Deterministic decoding on a seed. Inconsistent data outside the support
of the current plan do not affect the prediction for the queried edge. -/
namespace DT
open Finset
open scoped Classical

structure Bounds where
  j : ℕ
  arity : ℕ
  H : ℕ
  K : ℕ
  loss : ℕ
  missing : ℕ
  cap : ℕ
  batch : ℕ
  window : ℕ

namespace Scheme
variable {p : Sizes} (d : Scheme p)

/-- The base combinatorial resources, separated from the seed lemma. -/
structure Resources (b : Bounds) : Prop where
  smallLists : d.ListBound b.H
  connect : d.Connector b.j b.loss b.window
  arity : ∀ c, (d.scope c).card ≤ b.arity
  sparse : ∀ U : Finset p.Edge, U.card ≤ b.missing →
    ({ d.graph with erased := U } : Network p.Vtx p.Edge).Sparse
  cost : 60120^21 * p.edges^20 * b.arity ≤ b.batch^21
  budget : b.cap + b.K*b.batch ≤ b.window

/-- Canonical extension off the seed prevents counting the same assignment twice. -/
def canon (s : Finset p.Obj) (u : p.Row) : p.Row :=
  fun x => if x ∈ s then u x else d.defaultWord

noncomputable def answers (s : Finset p.Obj) (l : p.Obj → Finset p.Word) :=
  univ.filter fun u : p.Row =>
    (∀ x ∈ s, u x ∈ l x) ∧ d.coherent s u ∧ d.canon s u = u

def separates (s : Finset p.Obj) (l : p.Obj → Finset p.Word) (x : p.Obj) :=
  ∀ w ∈ l x, ∀ z ∈ l x, w ≠ z →
    ∃ y ∈ s, y ∈ d.nbr x ∧ d.report x y w ≠ d.report x y z

noncomputable def kept (a s : Finset p.Obj) (l : p.Obj → Finset p.Word) :=
  a.filter (d.separates s l)

def GoodSeed (b : Bounds) (a s : Finset p.Obj) (l : p.Obj → Finset p.Word) :=
  s ⊆ a ∧ s.card ≤ b.cap ∧ (d.answers s l).card < b.K ∧
  p.objects - (d.kept a s l).card ≤ b.missing

theorem answer_of_fit {s j : Finset p.Obj} {l} {v : View p}
    (h : d.Fits j l v) (sub : s ⊆ j) : d.canon s v.row ∈ d.answers s l := by
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
  · intro x hx
    simpa [canon,hx] using h.2 x (sub hx)
  · intro x hx y hy adj
    simpa [canon,hx,hy] using h.1.agree x (sub hx) y (sub hy) adj
  · funext x
    by_cases hx : x ∈ s <;> simp [canon,hx]

def aligns (s : Finset p.Obj) (μ : p.Row) (x : p.Obj) (w : p.Word) :=
  ∀ y ∈ s, y ∈ d.nbr x → d.report x y w = d.report y x (μ y)

/-- The default word is used only when no matching word is available. -/
noncomputable def tentative (s : Finset p.Obj) (l : p.Obj → Finset p.Word) (μ : p.Row)
    (e : p.Edge) : p.Value :=
  d.unpack e (if h : ∃ w ∈ l (d.home e), d.aligns s μ (d.home e) w
    then Classical.choose h else d.defaultWord)

theorem forced_input {s j : Finset p.Obj} {l} {v : View p}
    (h : d.Fits j l v) (sub : s ⊆ j) {e : p.Edge}
    (he : d.home e ∈ j) (sep : d.separates s l (d.home e)) :
    e ∈ v.seen ∧ v.data e = d.tentative s l (d.canon s v.row) e := by
  have alignsV : d.aligns s (d.canon s v.row) (d.home e) (v.row (d.home e)) := by
    intro y hy adj
    simpa [canon,hy] using h.1.agree (d.home e) he y (sub hy) adj
  have ok : ∃ w ∈ l (d.home e), d.aligns s (d.canon s v.row) (d.home e) w :=
    ⟨_,h.2 _ he,alignsV⟩
  have eq : v.row (d.home e) = Classical.choose ok := by
    by_contra hne
    obtain ⟨y,hy,adj,neq⟩ := sep _ (h.2 _ he) _ (Classical.choose_spec ok).1 hne
    exact neq ((alignsV y hy adj).trans ((Classical.choose_spec ok).2 y hy adj).symm)
  obtain ⟨a,b⟩ := h.1.stored e he
  refine ⟨a, ?_⟩
  rw [b,tentative,dif_pos ok,eq]

/-- Compile the recursive tree of interpolations to a total map. Soundness
is only required of its restriction to a compatible partial table. -/
theorem predictor (del : Finset p.Edge) {x n A}
    (plan : ({d.graph with erased := del} : Network p.Vtx p.Edge).Plan x n A) :
    ∃ f : (p.Edge → p.Value) → p.Edge → p.Value,
    ∀ (j : Finset p.Obj) (v : View p), d.Legal j v →
    ∀ z, (∀ e ∈ A, e ∈ v.seen ∧ v.data e = z e) →
    ∀ e ∈ d.graph.star x, e ∈ v.seen ∧ v.data e = f z e := by
  induction plan with
  | step x s sub sz price use known child ih =>
    have aux (i : p.Edge) : ∃ a : (p.Edge → p.Value) → p.Value,
        ∀ (j : Finset p.Obj) (v : View p), d.Legal j v →
        ∀ z, (∀ e ∈ use i, e ∈ v.seen ∧ v.data e = z e) →
        i ∈ s → i ∈ v.seen ∧ v.data i = a z := by
      by_cases hi : i ∈ s ∧ i ∈ del
      · obtain ⟨f,hf⟩ := ih i hi.1 hi.2
        exact ⟨fun z => f z i, fun j v hv z hz _ => hf j v hv z hz i
          (d.graph.star_other _ _)⟩
      · refine ⟨fun z => z i,fun _ _ _ _ hz h => hz _ ?_⟩
        rw [(known i h (fun hd => hi ⟨h,hd⟩)).2]
        exact mem_singleton_self _
    choose a ha using aux
    refine ⟨fun z => d.interpolate x s (fun i => a i z), ?_⟩
    intro j v hv z hz e he
    have onS (i) (hi : i ∈ s) := ha i j v hv z
      (fun u hu => hz u (mem_biUnion.mpr ⟨i,hi,hu⟩)) hi
    obtain ⟨h1,h2⟩ := hv.close x s sub sz (fun i hi => (onS i hi).1) e he
    exact ⟨h1, h2.trans (d.localInterp x s v.data _ (fun i hi => (onS i hi).2) e)⟩

/-- One support per predicate. This interface permits zero-arity predicates. -/
structure Decoder (a s : Finset p.Obj) (l : p.Obj → Finset p.Word) (b : Bounds) where
  candidate : p.Row → Cube p.Var
  support : p.Test → Finset p.Obj
  available : ∀ c, support c ⊆ a
  bound : ∀ c, (support c).card ≤ b.batch
  sound : ∀ c j v, d.Fits j l v → s ⊆ j → support c ⊆ j →
    d.test c (candidate (d.canon s v.row))

theorem make_decoder {b : Bounds} (res : d.Resources b)
    {a s : Finset p.Obj} {l} (seed : d.GoodSeed b a s l) :
    Nonempty (d.Decoder a s l b) := by
  let U := univ.filter fun e => d.home e ∉ d.kept a s l
  have loss : U.card ≤ b.missing := by
    have sub : U.image d.home ⊆ univ \ d.kept a s l := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ d.injective, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin] at h
    exact h.trans seed.2.2.2
  obtain ⟨cost, rd, plan, bound⟩ := Network.lemma8 _ (res.sparse U loss)
  choose f hf using fun e => d.predictor U (plan e)
  let need := fun c => (d.scope c).image d.loc
  let support := fun c => ((need c).biUnion rd).image d.home
  have ok (e) (i) (hi : i ∈ rd e) : d.home i ∈ d.kept a s l := by
    by_contra hn
    exact disjoint_left.mp (plan e).bounds.2 hi
      (show i ∈ U from mem_filter.mpr ⟨mem_univ _,hn⟩)
  refine ⟨⟨fun μ => d.reads (fun e => f e (d.tentative s l μ) e), support, ?_, ?_, ?_⟩⟩
  · intro c x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨e,_,hie⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (ok e i hie)).1
  · intro c
    apply card_image_le.trans
    apply card_biUnion_le.trans
    apply le_trans (sum_le_sum (s := need c) fun e _ => (plan e).bounds.1)
    apply (Nat.pow_le_pow_iff_left (by decide : 21 ≠ 0)).mp
    have h := bound (need c)
    rw [Fintype.card_fin] at h
    exact h.trans ((Nat.mul_le_mul_left _ (card_image_le.trans (res.arity c))).trans res.cost)
  · intro c j v hv sj hj
    have forceVar (i) (hi : i ∈ d.scope c) :
        d.loc i ∈ v.seen ∧ v.data (d.loc i) =
          f (d.loc i) (d.tentative s l (d.canon s v.row)) (d.loc i) := by
      refine hf (d.loc i) j v hv.1 _ ?_ _ (d.graph.star_left _)
      intro e he
      have incl : d.home e ∈ support c := mem_image_of_mem _ (mem_biUnion.mpr
        ⟨d.loc i, mem_image_of_mem _ hi,he⟩)
      exact d.forced_input hv sj (hj incl) (mem_filter.mp (ok (d.loc i) e he)).2
    apply d.depends c (d.reads v.data) _
    · intro i hi
      exact congrArg (d.bit i) (forceVar i hi).2
    · exact hv.1.check c fun i hi => (forceVar i hi).1

end Scheme
end DT
