import DT.SeedSample

/-! Remove the sampled defects and close under excessive loss. Maximality
of the deleted set packages the greedy deletion argument. -/
namespace DT.Scheme
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} {b : Bounds} {g : Scale}

private theorem internal_insert (x : p.Obj) (t : Finset p.Obj) (h : x ∉ t) :
    (d.near x t).card + d.internal t ≤ d.internal (insert x t) := by
  unfold internal
  rw [sum_insert h]
  have le (y) : (d.near y t).card ≤ (d.near y (insert x t)).card :=
    card_le_card (inter_subset_inter (Subset.refl _) (subset_insert ..))
  exact Nat.add_le_add (le x) (sum_le_sum fun y _ => le y)

theorem Geometry.prune_exists (gg : d.Geometry b g) {s bad : Finset p.Obj}
    (hs : bad ⊆ s) (sz : bad.card ≤ g.faults) :
    ∃ t, bad ⊆ t ∧ t ⊆ s ∧ t.card ≤ 2*bad.card ∧
      ∀ x ∈ s \ t, (d.near x t).card ≤ g.q := by
  let pool := s.powerset.filter fun t => bad ⊆ t ∧ t.card ≤ 2*bad.card ∧
    g.q*t.card ≤ g.q*bad.card + d.internal t
  have h0 : bad ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr hs, Subset.refl _,
    by omega, Nat.le_add_right ..⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image pool Finset.card ⟨bad,h0⟩
  obtain ⟨hsub,hb,hts,htc⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hsub
  refine ⟨t,hb,sub,hts,?_⟩
  intro x hx
  obtain ⟨xmem,xout⟩ := mem_sdiff.mp hx
  by_contra! large
  have nt : t.Nonempty := by
    by_contra h
    simp [near,not_nonempty_iff_eq_empty.mp h] at large
  have hsp := gg.sparse t (hts.trans ((Nat.mul_le_mul_left 2 sz).trans gg.prune))
  have lt : t.card < 2*bad.card := by
    have pos := Nat.mul_pos gg.qpos (card_pos.mpr nt)
    apply Nat.lt_of_mul_lt_mul_left (a := g.q)
    nlinarith only [htc,hsp,pos]
  have hnew : insert x t ∈ pool := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset xmem sub),
      hb.trans (subset_insert ..),by rw [card_insert_of_notMem xout]; omega,?_⟩
    rw [card_insert_of_notMem xout, mul_add,mul_one]
    have := internal_insert (d := d) x t xout
    omega
  have contr := hmax _ hnew
  rw [card_insert_of_notMem xout] at contr
  omega

private theorem retains {x : p.Obj} {l : p.Obj → Finset p.Word} {s t : Finset p.Obj}
    {q : ℕ} (good : d.spread s l (2*q) x) (le : (d.near x t).card ≤ q) :
    d.spread (s \ t) l q x := by
  intro w hw z hz ne
  have sub : d.diff x w z ∩ s ⊆ (d.diff x w z ∩ (s \ t)) ∪ d.near x t := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    by_cases ht : y ∈ t
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp a).1,ht⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,ht⟩⟩)
  have cnt := (good w hw z hz ne).trans ((card_le_card sub).trans (card_union_le ..))
  omega

theorem Geometry.separated_seed (gg : d.Geometry b g)
    {a : Finset p.Obj} {l : p.Obj → Finset p.Word}
    (loss : p.objects-a.card ≤ b.loss)
    (short : ∀ x ∈ a, (l x).card < b.H)
    (valid : ∀ x ∈ a, ∀ w ∈ l x, d.valid x w) :
    ∃ s ⊆ a, s.card ≤ b.cap ∧
      (∀ x ∈ s, d.spread s l g.q x) ∧
      p.objects - (d.kept a s l).card ≤ b.missing := by
  obtain ⟨s,sa,sz,defect,hit⟩ := gg.sample_exists loss short valid
  let bad := d.defects a l g.q s
  obtain ⟨t,ht,ts,nt,st⟩ := gg.prune_exists inter_subset_right hit
  let over := univ.filter fun x => g.q < (d.near x t).card
  have hOver : over.card ≤ 32*g.r*g.faults := by
    apply Nat.le_of_mul_le_mul_right _ gg.qpos
    have nle := nt.trans (Nat.mul_le_mul_left 2 hit)
    exact (gg.outside t (a := g.q)).trans ((Nat.mul_le_mul_right _ nle).trans_eq
      (by unfold Scale.degree; ring))
  have ok (x) (ha : x ∈ a) (hb : x ∉ bad) : d.spread s l (2*g.q) x :=
    by_contra fun hn => hb (mem_filter.mpr ⟨ha,hn⟩)
  refine ⟨s \ t, sdiff_subset.trans sa, (card_le_card sdiff_subset).trans sz, ?_, ?_⟩
  · intro x hx
    obtain ⟨xs,xt⟩ := mem_sdiff.mp hx
    exact retains (ok x (sa xs) fun h => xt (ht (mem_inter.mpr ⟨h,xs⟩))) (st x hx)
  · have sub : a ⊆ d.kept a (s \ t) l ∪ (bad ∪ over) := by
      intro x hx
      by_cases h : x ∈ bad ∪ over
      · exact mem_union_right _ h
      rw [mem_union,not_or] at h
      have le : (d.near x t).card ≤ g.q :=
        le_of_not_gt (fun ho => h.2 (mem_filter.mpr ⟨mem_univ _,ho⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨hx, d.separated gg.qpos
        (retains (ok x hx h.1) le)⟩)
    have hcnt := (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (card_union_le bad over) _))
    change bad.card ≤ _ at defect
    have := gg.lost
    omega

end DT.Scheme
