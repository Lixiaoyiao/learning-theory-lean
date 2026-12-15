import DT.Geometry

/-! Consistency turns a local symbol difference into a disagreement at
the opposite endpoint. Consequently any two answers differ on many arcs. -/
namespace DT.Scheme
open Finset
open scoped Classical
variable {p : Sizes} (d : Scheme p)
variable (s : Finset p.Obj)

noncomputable def disagreement (u v : p.Row) := s.filter (fun x => u x ≠ v x)

def changes (u v : p.Row) (x : p.Obj) := d.diff x (u x) (v x) ∩ s

def gap (u v : p.Row) := ∑ x ∈ s, (d.changes s u v x).card

variable {d s} {b : Bounds} {g : Scale} {l : p.Obj → Finset p.Word}

theorem different {u v : p.Row}
    (hu : u ∈ d.answers s l) (hv : v ∈ d.answers s l) (ne : u ≠ v) :
    (disagreement s u v).Nonempty := by
  by_contra h
  apply ne
  have h1 := (mem_filter.mp hu).2.2.2
  have h2 := (mem_filter.mp hv).2.2.2
  apply h1.symm.trans
  apply Eq.trans _ h2
  funext x
  by_cases hx : x ∈ s
  · have he : u x = v x := by_contra fun hn => h ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
    simp [canon,hx,he]
  · simp [canon,hx]

theorem Geometry.gap_lower (gg : d.Geometry b g) (dist : ∀ x ∈ s, d.spread s l g.q x)
    {u v : p.Row} (hu : u ∈ d.answers s l) (hv : v ∈ d.answers s l) (ne : u ≠ v) :
    (g.cutoff+1)*g.q ≤ d.gap s u v := by
  let D := disagreement s u v
  have hn := card_pos.mpr (show D.Nonempty from different hu hv ne)
  have lu := (mem_filter.mp hu).2
  have lv := (mem_filter.mp hv).2
  have localGap (x) (hx : x ∈ D) : g.q ≤ (d.changes s u v x).card := by
    obtain ⟨hs,hne⟩ := mem_filter.mp hx
    exact dist x hs _ (lu.1 x hs) _ (lv.1 x hs) hne
  have inc (x) (hx : x ∈ D) : d.changes s u v x ⊆ d.near x D := by
    intro y hy
    obtain ⟨h1,ys⟩ := mem_inter.mp hy
    obtain ⟨adj,neq⟩ := mem_filter.mp h1
    have xs := (mem_filter.mp hx).1
    apply mem_inter.mpr
    refine ⟨adj,mem_filter.mpr ⟨ys,?_⟩⟩
    intro eq
    apply neq
    rw [lu.2.1 x xs y ys adj,lv.2.1 x xs y ys adj,eq]
  have ha : D.card*g.q ≤ ∑ x ∈ D, (d.changes s u v x).card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum localGap
  have large : g.cutoff < D.card := by
    by_contra! h
    have hle : D.card*g.q ≤ d.internal D :=
      ha.trans (sum_le_sum fun x hx => card_le_card (inc x hx))
    have hs := gg.sparse D h
    have hpos := Nat.mul_pos hn gg.qpos
    nlinarith
  exact (Nat.mul_le_mul_right g.q large).trans
    (ha.trans (sum_le_sum_of_subset (filter_subset ..)))

variable (d s)

/-- Ordered pairs of posterior answers that disagree on the symbol sent
from x to y. -/
def differentAt (a : Finset p.Row) (x y : p.Obj) :=
  (a ×ˢ a).filter (fun z => d.report x y (z.1 x) ≠ d.report x y (z.2 x))

theorem exchange (a : Finset p.Row) :
    (∑ x ∈ s, ∑ y ∈ d.near x s, (d.differentAt a x y).card) =
      ∑ z ∈ a ×ˢ a, d.gap s z.1 z.2 := by
  unfold gap
  rw [sum_comm (s := a ×ˢ a)]
  apply sum_congr rfl
  intro x _
  have eq (u v : p.Row) :
      d.changes s u v x = (d.near x s).filter fun y =>
        d.report x y (u x) ≠ d.report x y (v x) := by
    ext y
    simp [changes,diff,near,and_assoc,and_comm]
  unfold differentAt
  simp_rw [eq,card_filter]
  rw [sum_comm]

variable {d s}

theorem Geometry.symbol_pairs (gg : d.Geometry b g) (dist : ∀ x ∈ s, d.spread s l g.q x)
    {a : Finset p.Row} (sub : a ⊆ d.answers s l) :
    (a.card * (a.card-1))*((g.cutoff+1)*g.q) ≤
      ∑ x ∈ s, ∑ y ∈ d.near x s, (d.differentAt a x y).card := by
  rw [d.exchange,sum_product]
  rw [mul_assoc, ← sum_const_nat (s := a)
    (f := fun _ => (a.card-1)*((g.cutoff+1)*g.q)) (fun _ _ => rfl)]
  apply sum_le_sum
  intro u hu
  have eq := card_erase_of_mem hu
  rw [← eq, ← sum_const_nat (s := a.erase u)
    (f := fun _ => (g.cutoff+1)*g.q) (fun _ _ => rfl)]
  apply le_trans _ (sum_le_sum_of_subset (erase_subset u a))
  exact sum_le_sum fun v hv => gg.gap_lower dist (sub hu) (sub (mem_erase.mp hv).2)
    (mem_erase.mp hv).1.symm

end DT.Scheme
