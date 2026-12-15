import DT.Finite

/-! Path enumeration and one-sided finite search. Only a successful
predicate check can produce an assignment. A single passing marker set
suffices, even if the input tree repeats tests. -/
namespace DT
open Finset
open scoped Classical

namespace Encoding
variable {I E M : Type} [DecidableEq I] [DecidableEq M] (d : Encoding I E M)

def paths : Tree I Bool → Finset (Finset M)
  | .leaf true => ∅
  | .leaf false => {∅}
  | .node i l r => (paths l).image (insert (d.charge i false)) ∪
      (paths r).image (insert (d.charge i true))

omit [DecidableEq I] in
theorem paths_count (t : Tree I Bool) : (d.paths t).card ≤ t.leaves := by
  induction t with
  | leaf z => cases z <;> simp [paths, Tree.leaves]
  | node i l r hl hr =>
    rw [paths,Tree.leaves]
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans hl)
      (card_image_le.trans hr))

theorem occurs (t : Tree I Bool) (x : Cube I) (h : t.eval x = false) :
    d.markers t x ∈ d.paths t := by
  induction t with
  | leaf z =>
    change z = false at h
    subst z
    simp [paths,markers,Tree.path]
  | node i l r hl hr =>
    rw [paths]
    cases hx : x i
    · have h' : l.eval x = false := by simpa [Tree.eval,hx] using h
      exact mem_union_left _ (mem_image.mpr ⟨_,hl h',by simp [markers,Tree.path,hx]⟩)
    · have h' : r.eval x = false := by simpa [Tree.eval,hx] using h
      exact mem_union_right _ (mem_image.mpr ⟨_,hr h',by simp [markers,Tree.path,hx]⟩)

end Encoding

variable {p : Sizes} {d : Scheme p} {b : Bounds} {u : Layout d} {r : u.Records}

namespace Scheme

/-- Fixed data for a marker set. In particular, there is no solution field. -/
structure Pool (d : Scheme p) (b : Bounds) (m : Finset p.Marker) where
  available : Finset p.Obj
  seed : Finset p.Obj
  good : d.GoodSeed b available seed (d.menu m)
  fit : ∀ j ⊆ available, j.card ≤ b.window → ∃ v, d.Fits j (d.menu m) v
  decoder : d.Decoder available seed (d.menu m) b

theorem pool_exists (res : d.Resources b) (seeds : d.SeedProperty b) (m : Finset p.Marker)
    (valid : m.card ≤ 5*p.P*b.j ∧ Covers d.hit m) : Nonempty (Pool d b m) := by
  obtain ⟨a,loss,short,fit⟩ := d.prepare res.smallLists res.connect m valid.1 valid.2
  obtain ⟨s,good⟩ := seeds _ _ loss short fun _ _ _ hw => (mem_filter.mp hw).2.1
  obtain ⟨dec⟩ := d.make_decoder res good
  exact ⟨⟨a,s,good,fit,dec⟩⟩

variable {m : Finset p.Marker} (pool : Pool d b m)

noncomputable def Pool.candidates :=
  (d.answers pool.seed (d.menu m)).image pool.decoder.candidate

theorem Pool.count : pool.candidates.card < b.K :=
  lt_of_le_of_lt card_image_le pool.good.2.2.1

theorem Pool.success (res : d.Resources b) :
    ∃ y ∈ pool.candidates, d.Solves y := by
  obtain ⟨μ,hμ,ok⟩ := d.simultaneous pool.good pool.decoder res.budget pool.fit
  exact ⟨_,mem_image_of_mem _ hμ,ok⟩

end Scheme

/-- A selector fixed on the finite family of covers. It need not know
whether the target is satisfiable. -/
structure Search (d : Scheme p) (b : Bounds) where
  res : d.Resources b
  seeds : d.SeedProperty b

namespace Search
variable (q : Search d b)

noncomputable def covers (b : Bounds) (r : u.Records) (t : Tree u.Bit Bool) :=
  ((u.encoding r).paths t).filter (fun m => m.card ≤ 5*p.P*b.j ∧ Covers d.hit m)

theorem cover_tests (r : u.Records) (t : Tree u.Bit Bool) :
    (covers b r t).card ≤ t.leaves :=
  (card_filter_le ..).trans ((u.encoding r).paths_count _)

noncomputable def shortlist (r : u.Records) (t : Tree u.Bit Bool) :=
  if h : (covers b r t).Nonempty then
    let pool := Classical.choice (Scheme.pool_exists q.res q.seeds _
      (mem_filter.mp (Classical.choose_spec h)).2)
    pool.candidates
  else ∅

theorem checks (r : u.Records) (t : Tree u.Bit Bool) :
    (q.shortlist r t).card ≤ b.K := by
  unfold shortlist
  split
  · exact Scheme.Pool.count _ |>.le
  · simp

theorem success {t} (h : u.Recovered r b t) : ∃ y ∈ q.shortlist r t, d.Solves y := by
  obtain ⟨x,hx,_,hit,sm,_⟩ := h
  have hne : (covers b r t).Nonempty :=
    ⟨_,mem_filter.mpr ⟨(u.encoding r).occurs _ x hx,sm,hit⟩⟩
  rw [shortlist,dif_pos hne]
  exact Scheme.Pool.success _ q.res

noncomputable def extract (r : u.Records) (t : Tree u.Bit Bool) : Option (Cube p.Var) :=
  if h : ∃ y ∈ q.shortlist r t, d.Solves y then some (Classical.choose h) else none

theorem sound {t y} (h : q.extract r t = some y) : d.Solves y := by
  unfold extract at h
  split at h
  · rename_i hs
    rw [← Option.some.inj h]
    exact (Classical.choose_spec hs).2
  · contradiction

theorem complete (red : u.FiniteReduction r b) (t : Tree u.Bit Bool)
    (size : t.leaves ≤ 2^(4*p.P*b.j))
    (err : 2^(u.width+3) * errors (u.encoding r).target t ≤ Fintype.card (Cube u.Bit)) :
    ∃ y, q.extract r t = some y ∧ d.Solves y := by
  have hs := q.success (red.recover _ size err)
  exact ⟨_,by rw [extract,dif_pos hs],(Classical.choose_spec hs).2⟩

end Search
end DT

namespace DT
open scoped Classical

/-- A single decoder, fixed before seeing the approximating tree. The
list and path bounds hold even outside the accuracy promise. -/
theorem theorem7_search {p : Sizes} {d : Scheme p} {b : Bounds} {g : Scale}
    (book : Codebook d) (input : Inputs d b) (geo : d.Geometry b g)
    (mix : d.GraphTest b g) (u : Layout d) (pars : u.Parameters b) :
    ∃ (r : u.Records) (q : Search d b), u.FiniteReduction r b ∧
      ∀ t : Tree u.Bit Bool,
        ((u.encoding r).paths t).card ≤ t.leaves ∧
        (q.shortlist r t).card ≤ b.K ∧
        (∀ y, q.extract r t = some y → d.Solves y) ∧
        (t.leaves ≤ 2^(4*p.P*b.j) →
         2^(u.width+3) * errors (u.encoding r).target t ≤ Fintype.card (Cube u.Bit) →
         ∃ y, q.extract r t = some y ∧ d.Solves y) := by
  obtain ⟨_,_,r,red⟩ := theorem7 book input geo mix u pars
  let q : Search d b := ⟨input.resources,Scheme.lemma10 geo mix.toMixing⟩
  exact ⟨r,q,red,fun t => ⟨(u.encoding r).paths_count t,q.checks r t,fun _ => q.sound,
    q.complete red t⟩⟩

end DT
