import DT.Layout

/-! Connected components and uniqueness of the local record labels. -/
namespace DT.Layout
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} (u : Layout d)

theorem member_size (e : d.Pattern) : (u.members e).card = u.T := by
  rw [members, card_image_of_injective _ (show Function.Injective (u.chosen e)
    from fun _ _ h => (Prod.mk.inj h).1), u.size]

theorem link_size (e : d.Pattern) (x : p.Obj) : (u.links e x).card ≤ 32 :=
  card_image_le.trans ((card_le_card inter_subset_right).trans (u.degree _))

theorem links_internal (e : d.Pattern) (x : p.Obj) : u.links e x ⊆ u.members e :=
  Finset.image_subset_image inter_subset_left

theorem links_connected (e : d.Pattern) (s : Finset p.Copy) (sub : s ⊆ u.members e)
    (hs : s.Nonempty) (cl : ∀ c ∈ s, u.links e c.1 ⊆ s) : s = u.members e := by
  let a := s.image Prod.fst
  have ha : a ⊆ e.val.1 := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact (u.mem_members.mp (sub hc)).1
  have eq := u.connected e a ha (hs.image _) (by
    intro x hx y hy adj
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨u.chosen e y, cl c hc
      (mem_image_of_mem _ (mem_inter.mpr ⟨hy,adj⟩)),rfl⟩)
  apply Subset.antisymm sub
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨b,hb,hbx⟩ := mem_image.mp (show x ∈ a by rwa [eq])
  have id : u.chosen e x = b := Prod.ext hbx.symm (by
    rw [← hbx]; exact (u.mem_members.mp (sub hb)).2.symm)
  rwa [id]

theorem label_uniqueness (e f : d.Pattern) (eq : u.members e = u.members f)
    (hl : ∀ c ∈ u.members e, u.label e c = u.label f c) : e = f := by
  have sets : e.val.1 = f.val.1 := by
    ext x
    constructor
    · intro h
      have hm : u.chosen e x ∈ u.members f := eq ▸ (u.chosen_mem e).mpr h
      exact (u.mem_members.mp hm).1
    · intro h
      have hm : u.chosen f x ∈ u.members e := eq.symm ▸ (u.chosen_mem f).mpr h
      exact (u.mem_members.mp hm).1
  apply Subtype.ext
  refine Prod.ext sets ?_
  funext x
  by_cases hx : x ∈ e.val.1
  · exact congrArg Prod.snd (hl _ ((u.chosen_mem e).mpr hx))
  · rw [e.property.2.2.1 x hx, f.property.2.2.1 x (by rwa [← sets])]

theorem ordinary_size (e : d.Pattern) {x} (hx : x ∈ e.val.1) :
    7*p.positions ≤ 8*(ordinary e x).card := by
  have hx' := (e.property.2.1 x hx).2
  have h := card_filter_add_card_filter_not (s := (univ : Finset p.Pos))
    (fun i => e.val.2 x i = univ)
  rw [card_univ,Fintype.card_fin] at h
  unfold ordinary
  simp only [ne_eq]
  omega

theorem ordinary_short (e : d.Pattern) {x} (hx : x ∈ e.val.1) {i} (hi : i ∈ ordinary e x) :
    (e.val.2 x i).card ≤ d.L := (e.property.2.1 x hx).1 i |>.resolve_right (mem_filter.mp hi).2

theorem ordinary_inter {e f : d.Pattern} {x y} (hx : x ∈ e.val.1) (hy : y ∈ f.val.1)
    (hp : 0 < p.positions) : (ordinary e x ∩ ordinary f y).Nonempty := by
  have h := card_union_add_card_inter (ordinary e x) (ordinary f y)
  have hu := card_le_univ (ordinary e x ∪ ordinary f y)
  rw [Fintype.card_fin] at hu
  have := ordinary_size e hx
  have := ordinary_size f hy
  exact card_pos.mp (by omega)

private theorem list_incl (a b : Finset p.Pos) (h : first a = first b)
    (step : ∀ i ∈ a ∩ b, after a i = after b i) : a ⊆ b := by
  by_contra he
  have ch : (a \ b).Nonempty := sdiff_nonempty.mpr he
  let i := (a \ b).min' ch
  obtain ⟨ia,ib⟩ := mem_sdiff.mp (show i ∈ a \ b from min'_mem _ ch)
  have mem (s t : Finset p.Pos) (hi : i ∈ s) (le : ∀ j ∈ s, i ≤ j) (hf : first s = first t) :
      i ∈ t := by
    have hs : s.Nonempty := ⟨i,hi⟩
    have eq := le_antisymm (min'_le _ i hi) (le _ (min'_mem _ hs))
    rw [first, dif_pos hs, eq, first] at hf
    split at hf
    · rename_i ht
      rw [Option.some.inj hf]
      exact min'_mem _ ht
    · contradiction
  apply ib
  by_cases prev : (a.filter fun j => j < i).Nonempty
  · let j := (a.filter fun j => j < i).max' prev
    obtain ⟨ja,lt⟩ := mem_filter.mp (show j ∈ _ from max'_mem _ prev)
    have jb : j ∈ b := by
      by_contra hn
      exact (not_le.mpr lt) (min'_le _ _ (mem_sdiff.mpr ⟨ja,hn⟩))
    apply (mem_filter.mp (mem (a.filter fun k => j < k) (b.filter fun k => j < k)
      (mem_filter.mpr ⟨ia,lt⟩) ?_ (step j (mem_inter.mpr ⟨ja,jb⟩)))).1
    intro k hk
    apply le_of_not_gt
    intro hki
    exact (not_le.mpr (mem_filter.mp hk).2)
      (le_max' _ k (mem_filter.mpr ⟨(mem_filter.mp hk).1,hki⟩))
  · exact mem a b ia (fun j hj => le_of_not_gt fun lt =>
      prev ⟨j,mem_filter.mpr ⟨hj,lt⟩⟩) h

/-- Equality at common ordinary positions determines even the wildcards. -/
theorem fields_determine {e f : d.Pattern} {c : p.Copy}
    (ne : (ordinary e c.1 ∩ ordinary f c.1).Nonempty)
    (h : ∀ i ∈ ordinary e c.1 ∩ ordinary f c.1, u.fields e c.1 i = u.fields f c.1 i) :
    u.label e c = u.label f c := by
  obtain ⟨i,hi⟩ := ne
  have start := congrArg (fun a : p.Fields => a.2.1) (h i hi)
  have step (j) (hj : j ∈ ordinary e c.1 ∩ ordinary f c.1) :=
    congrArg (fun a : p.Fields => a.2.2.1) (h j hj)
  have eq : ordinary e c.1 = ordinary f c.1 := Subset.antisymm
    (list_incl _ _ start step)
    (list_incl _ _ start.symm fun j hj => (step j (by rwa [inter_comm])).symm)
  refine Prod.ext (congrArg (fun a : p.Fields => a.1) (h i hi)) ?_
  change e.val.2 c.1 = f.val.2 c.1
  funext j
  by_cases hj : j ∈ ordinary e c.1
  · exact congrArg (fun a : p.Fields => a.2.2.2)
      (h j (mem_inter.mpr ⟨hj,by rwa [← eq]⟩))
  · have hn : j ∉ ordinary f c.1 := by rwa [← eq]
    simp only [ordinary, mem_filter, mem_univ, true_and, not_not] at hj hn
    exact hj.trans hn.symm

end DT.Layout
