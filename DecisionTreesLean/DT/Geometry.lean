import DT.Decode

/-! Graph and integrality conditions for the seed lemma. Δ = 16 r q,
where a fraction 1/r is sampled. With repeated neighbors one may use one
edge per neighbor, bundling the shared symbols, and count those objects
among the distance exceptions. -/
namespace DT
open Finset
open scoped Classical

structure Scale where
  r : ℕ
  q : ℕ
  faults : ℕ
  cutoff : ℕ
  exceptional : ℕ
  rounds : ℕ
  half : ℕ

abbrev Scale.degree (g : Scale) := 16*g.r*g.q

namespace Scheme
variable {p : Sizes} (d : Scheme p)

def near (x : p.Obj) (s : Finset p.Obj) := d.nbr x ∩ s
def internal (s : Finset p.Obj) := ∑ x ∈ s, (d.near x s).card
def diff (x : p.Obj) (w z : p.Word) :=
  (d.nbr x).filter fun y => d.report x y w ≠ d.report x y z

def spread (s : Finset p.Obj) (l : p.Obj → Finset p.Word) (q : ℕ) (x : p.Obj) :=
  ∀ w ∈ l x, ∀ z ∈ l x, w ≠ z → q ≤ (d.diff x w z ∩ s).card

theorem separated {s : Finset p.Obj} {l q x} (hq : 0 < q) (h : d.spread s l q x) :
    d.separates s l x := by
  intro w hw z hz ne
  obtain ⟨i,hi⟩ := card_pos.mp (hq.trans_le (h w hw z hz ne))
  obtain ⟨a,b⟩ := mem_inter.mp hi
  exact ⟨i,b,mem_filter.mp a⟩

structure Geometry (b : Bounds) (g : Scale) : Prop where
  positive : 0 < p.objects
  rpos : 0 < g.r
  qpos : 0 < g.q
  fpos : 0 < g.faults
  symm : ∀ x y, y ∈ d.nbr x ↔ x ∈ d.nbr y
  loopless : ∀ x, x ∉ d.nbr x
  degree : ∀ x, (d.nbr x).card ≤ g.degree
  distance : ∃ exc : Finset p.Obj, exc.card ≤ g.exceptional ∧
    ∀ x ∉ exc, ∀ w z, d.valid x w → d.valid x z → w ≠ z →
      4*g.r*g.q ≤ (d.diff x w z).card
  sparse : ∀ s : Finset p.Obj, s.card ≤ g.cutoff → 4*d.internal s ≤ g.q*s.card
  prune : 2*g.faults ≤ g.cutoff
  sample : 4 * (g.q * (g.exceptional + 16*b.loss) + p.objects * (16*b.H^2))
            ≤ g.q * (g.r*g.faults)
  size : 2*p.objects ≤ g.r*b.cap
  lost : b.loss + g.r*g.faults + 32*g.r*g.faults ≤ b.missing

variable {d} {b : Bounds} {g : Scale}

theorem Geometry.outside (gg : d.Geometry b g) (s : Finset p.Obj) {a : ℕ} :
    #{x | a < (d.near x s).card} * a ≤ s.card * g.degree := by
  let t := univ.filter (fun x => a < (d.near x s).card)
  have deq (x : p.Obj) : (d.near x s).card = ∑ y ∈ s, if x ∈ d.nbr y then 1 else 0 := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext y
    simp [near,gg.symm x y,and_comm]
  calc
    t.card*a = ∑ _ ∈ t, a := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ x ∈ t, (d.near x s).card := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x, (d.near x s).card := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ y ∈ s, (d.nbr y).card := by
      simp_rw [deq]
      rw [sum_comm]
      simp
    _ ≤ _ := by simpa only [nsmul_eq_mul, Nat.cast_id] using
      sum_le_card_nsmul s (fun y => (d.nbr y).card) _ (fun y _ => gg.degree y)

theorem Geometry.degrade (gg : d.Geometry b g) (a : Finset p.Obj)
    (loss : p.objects-a.card ≤ b.loss) :
    ∃ exc : Finset p.Obj, exc.card ≤ g.exceptional + 16*b.loss ∧
    ∀ x ∉ exc, ∀ w z, d.valid x w → d.valid x z → w ≠ z →
      3*g.r*g.q ≤ (d.diff x w z ∩ a).card := by
  obtain ⟨e,he,ed⟩ := gg.distance
  let bad := univ.filter fun x => g.r*g.q < (d.near x aᶜ).card
  have h := gg.outside aᶜ (a := g.r*g.q)
  have hs : aᶜ.card ≤ b.loss := by rw [card_compl,Fintype.card_fin]; exact loss
  have size : bad.card ≤ 16*b.loss := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos gg.rpos gg.qpos)
    exact h.trans ((Nat.mul_le_mul_right _ hs).trans_eq (by unfold Scale.degree; ring))
  refine ⟨e ∪ bad, (card_union_le ..).trans (Nat.add_le_add he size), ?_⟩
  intro x hx w z hw hz ne
  rw [mem_union,not_or] at hx
  have hd := ed x hx.1 w z hw hz ne
  have hm : (d.near x aᶜ).card ≤ g.r*g.q :=
    le_of_not_gt fun h' => hx.2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have sub : d.diff x w z ⊆ (d.diff x w z ∩ a) ∪ d.near x aᶜ := by
    intro y hy
    by_cases hya : y ∈ a
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,hya⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hy).1,mem_compl.mpr hya⟩)
  have cnt := (card_le_card sub).trans (card_union_le ..)
  nlinarith only [cnt,hm,hd]

end Scheme
end DT
