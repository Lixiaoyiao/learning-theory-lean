import LeanPapers.DirectSums.Risk.MeasurableThresholdMenus
import Mathlib.Data.Finset.Max

/-! Fixed finite slots for weighted stage menus with arbitrary labels. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {E Y Q : Type*} [Fintype E]

/-- Represent each retained label once, by the least expert index that
predicts it. The ordering is on finite indices, with no ordering on labels. -/
def menuRepresentativeSlots (labels : E → Y) (L : Finset Y) : Finset E :=
  Finset.univ.filter (fun i =>
    labels i ∈ L ∧ ∀ j, (Fintype.equivFin E) j < (Fintype.equivFin E) i → labels j ≠ labels i)

theorem menuRepresentativeSlots_injOn (labels : E → Y) (L : Finset Y) :
    Set.InjOn labels (menuRepresentativeSlots labels L) := by
  intro i hi j hj he
  have hi' := (Finset.mem_filter.mp hi).2.2
  have hj' := (Finset.mem_filter.mp hj).2.2
  by_contra hne
  have hfin := (Fintype.equivFin E).injective.ne hne
  rcases lt_or_gt_of_ne hfin with hlt|hgt
  · exact hj' i hlt he
  · exact hi' j hgt he.symm

theorem menuRepresentativeSlots_image (labels : E → Y) (L : Finset Y)
    (hL : L ⊆ Finset.univ.image labels) :
    (menuRepresentativeSlots labels L).image labels = L := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hi).2.1
  · intro hy
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hL hy)
    let e := Fintype.equivFin E
    let S : Finset (Fin (Fintype.card E)) :=
      Finset.univ.filter (fun k => labels (e.symm k) = y)
    have hS : S.Nonempty := ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Equiv.symm_apply_apply] using hi⟩⟩
    let k := S.min' hS
    have hkS : k ∈ S := Finset.min'_mem _ _
    have hk : labels (e.symm k) = y := (Finset.mem_filter.mp hkS).2
    apply Finset.mem_image.mpr
    refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hk], ?_⟩, hk⟩
    intro j hj hjy
    have hj' : e j ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Equiv.symm_apply_apply, hk] using hjy⟩
    have hmin : k ≤ e j := S.min'_le (e j) hj'
    have hlt : e j < k := by simpa only [e,Equiv.apply_symm_apply] using hj
    exact (not_lt_of_ge hmin) hlt

theorem menuRepresentativeSlots_card (labels : E → Y) (L : Finset Y)
    (hL : L ⊆ Finset.univ.image labels) :
    (menuRepresentativeSlots labels L).card = L.card := by
  rw [← Finset.card_image_of_injOn (menuRepresentativeSlots_injOn labels L),
    menuRepresentativeSlots_image labels L hL]

theorem measurableSet_menuRepresentativeSlot [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableEq Y]
    (labels : Q → E → Y) (L : Q → Finset Y)
    (hl : ∀ i, Measurable (fun q => labels q i))
    (hL : MeasurableSet {z : Q × Y | z.2 ∈ L z.1}) (i : E) :
    MeasurableSet {q | i ∈ menuRepresentativeSlots (labels q) (L q)} := by
  have hmem : MeasurableSet {q | labels q i ∈ L q} :=
    hL.preimage (measurable_id.prodMk (hl i))
  have hleast : MeasurableSet {q | ∀ j, (Fintype.equivFin E) j < (Fintype.equivFin E) i →
      labels q j ≠ labels q i} := by
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hji : (Fintype.equivFin E) j < (Fintype.equivFin E) i
    · simpa only [hji,true_implies] using (measurableSet_eq_fun (hl j) (hl i)).compl
    · simp only [hji,false_implies,setOf_true,MeasurableSet.univ]
  simpa only [menuRepresentativeSlots,Finset.mem_filter,Finset.mem_univ,true_and] using hmem.inter hleast

theorem measurable_menuRepresentativeSlots_card [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableEq Y]
    (labels : Q → E → Y) (L : Q → Finset Y)
    (hl : ∀ i, Measurable (fun q => labels q i))
    (hL : MeasurableSet {z : Q × Y | z.2 ∈ L z.1}) :
    Measurable (fun q => ((menuRepresentativeSlots (labels q) (L q)).card : ℝ)) := by
  have he (q : Q) : ((menuRepresentativeSlots (labels q) (L q)).card : ℝ) =
      ∑ i : E, if i ∈ menuRepresentativeSlots (labels q) (L q) then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [nsmul_eq_mul]
  simp_rw [he]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (measurableSet_menuRepresentativeSlot labels L hl hL i) measurable_const measurable_const)

section Weighted

variable {J : Type*} [Fintype J] {Experts : J → Type*} [∀ j, Fintype (Experts j)]

/-- A separate default slot and the finitely many slots of each stage. -/
abbrev WeightedMenuSlot (Experts : J → Type*) := Option (Σ j, Experts j)

/-- The actual labels of the stage slots, allowing the same label to
appear in different stages. -/
def weightedMenuSlotLabels (default : Y) (labels : (j : J) → Q → Experts j → Y)
    (q : Q) : WeightedMenuSlot Experts → Y :=
  fun o => o.elim default (fun s => labels s.1 q s.2)

private def localSlotMass (share : ℝ) (labels : E → Y) (L : Finset Y) (i : E) : ℝ :=
  if i ∈ menuRepresentativeSlots labels L then share / ((menuRepresentativeSlots labels L).card : ℝ) else 0

private theorem localSlotMass_nonneg (share : ℝ) (hs : 0 ≤ share) (labels : E → Y) (L : Finset Y) (i : E) :
    0 ≤ localSlotMass share labels L i := by
  unfold localSlotMass
  split
  · exact div_nonneg hs (Nat.cast_nonneg _)
  · exact le_rfl

private theorem localSlotMass_sum (share : ℝ) (labels : E → Y) (L : Finset Y) :
    ∑ i, localSlotMass share labels L i =
      if (menuRepresentativeSlots labels L).Nonempty then share else 0 := by
  unfold localSlotMass
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  by_cases H : (menuRepresentativeSlots labels L).Nonempty
  · rw [if_pos H,mul_comm,div_mul_cancel₀ _]
    exact_mod_cast (Finset.card_pos.mpr H).ne'
  · rw [if_neg H,Finset.not_nonempty_iff_eq_empty.mp H]
    simp

/-- Uniform mass on the representative slots of each stage. The default
receives all remaining mass, including unused shares of empty stages. -/
def weightedMenuSlotLaw (shares : J → ℝ) (hs : ∀ j, 0 ≤ shares j)
    (hhalf : ∑ j, shares j ≤ 1/2)
    (labels : (j : J) → Q → Experts j → Y) (L : J → Q → Finset Y) (q : Q) :
    Law (WeightedMenuSlot Experts) where
  mass := fun o => o.elim
    (1-∑ j,∑ i, localSlotMass (shares j) (labels j q) (L j q) i)
    (fun s => localSlotMass (shares s.1) (labels s.1 q) (L s.1 q) s.2)
  mass_nonneg := by
    intro o
    cases o with
    | some s => exact localSlotMass_nonneg _ (hs _) _ _ _
    | none =>
      apply sub_nonneg.mpr
      apply le_trans _ ((show (1:ℝ)/2 ≤ 1 by norm_num).trans' hhalf)
      exact Finset.sum_le_sum (fun j _ => by rw [localSlotMass_sum]; split_ifs <;> simp [hs])
  sum_mass := by
    rw [Fintype.sum_option,Fintype.sum_sigma]
    change 1-(∑ j, ∑ i, localSlotMass (shares j) (labels j q) (L j q) i) +
      (∑ j, ∑ i, localSlotMass (shares j) (labels j q) (L j q) i) = 1
    ring

theorem weightedMenuSlotLaw_default_lower (shares : J → ℝ) (hs : ∀ j, 0 ≤ shares j)
    (hhalf : ∑ j, shares j ≤ 1/2)
    (labels : (j : J) → Q → Experts j → Y) (L : J → Q → Finset Y) (q : Q) :
    1/2 ≤ (weightedMenuSlotLaw shares hs hhalf labels L q).mass none := by
  have H : (∑ j, ∑ i, localSlotMass (shares j) (labels j q) (L j q) i) ≤ ∑ j, shares j :=
    Finset.sum_le_sum (fun j _ => by rw [localSlotMass_sum]; split_ifs <;> simp [hs])
  change 1/2 ≤ 1-_
  linarith only [H,hhalf]

theorem weightedMenuSlotLaw_label_ge_share (shares : J → ℝ) (hs : ∀ j, 0 ≤ shares j)
    (hhalf : ∑ j, shares j ≤ 1/2) (default : Y)
    (labels : (j : J) → Q → Experts j → Y) (L : J → Q → Finset Y) (q : Q)
    (j : J) {y : Y} (hCover : L j q ⊆ Finset.univ.image (labels j q)) (hy : y ∈ L j q) :
    shares j/((L j q).card:ℝ) ≤
      menuLabelMass (weightedMenuSlotLabels default labels q) (weightedMenuSlotLaw shares hs hhalf labels L q) y := by
  let p := weightedMenuSlotLaw shares hs hhalf labels L q
  rw [← menuRepresentativeSlots_image (labels j q) (L j q) hCover] at hy
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hy
  let s : WeightedMenuSlot Experts := some ⟨j,i⟩
  have hm : p.mass s = shares j / ((L j q).card : ℝ) := by
    change localSlotMass (shares j) (labels j q) (L j q) i = _
    rw [localSlotMass,if_pos hi,menuRepresentativeSlots_card _ _ hCover]
  have H : weightedMenuSlotLabels default labels q s = y := he
  unfold menuLabelMass
  have hex : (if weightedMenuSlotLabels default labels q s = y then p.mass s else 0) = p.mass s := if_pos H
  rw [← hm, ← hex]
  exact Finset.single_le_sum (f := fun i => if weightedMenuSlotLabels default labels q i = y then p.mass i else 0)
    (fun j _ => ite_nonneg (p.mass_nonneg j) le_rfl) (Finset.mem_univ s)

theorem weightedMenuSlotLaw_default_label_lower (shares : J → ℝ) (hs : ∀ j, 0 ≤ shares j)
    (hhalf : ∑ j, shares j ≤ 1/2) (default : Y)
    (labels : (j : J) → Q → Experts j → Y) (L : J → Q → Finset Y) (q : Q) :
    1/2 ≤ menuLabelMass (weightedMenuSlotLabels default labels q)
      (weightedMenuSlotLaw shares hs hhalf labels L q) default := by
  let p := weightedMenuSlotLaw shares hs hhalf labels L q
  have hl : weightedMenuSlotLabels default labels q none = default := rfl
  have H := Finset.single_le_sum
    (f := fun i : WeightedMenuSlot Experts => if weightedMenuSlotLabels default labels q i = default then p.mass i else 0)
    (fun i _ => ite_nonneg (p.mass_nonneg i) le_rfl) (Finset.mem_univ none)
  change (if weightedMenuSlotLabels default labels q none = default then p.mass none else 0) ≤ _ at H
  rw [if_pos hl] at H
  exact (weightedMenuSlotLaw_default_lower shares hs hhalf labels L q).trans H

theorem weightedMenuSlotLaw_label_pos_iff (shares : J → ℝ) (hs : ∀ j, 0 < shares j)
    (hhalf : ∑ j, shares j ≤ 1/2) (default : Y) (labels : (j : J) → Q → Experts j → Y)
    (L : J → Q → Finset Y) (q : Q) (hCover : ∀ j, L j q ⊆ Finset.univ.image (labels j q)) (y : Y) :
    0 < menuLabelMass (weightedMenuSlotLabels default labels q)
      (weightedMenuSlotLaw shares (fun j => (hs j).le) hhalf labels L q) y ↔
        y = default ∨ ∃ j, y ∈ L j q := by
  constructor
  · intro h
    by_contra! hn
    have hZero : menuLabelMass (weightedMenuSlotLabels default labels q)
        (weightedMenuSlotLaw shares (fun j => (hs j).le) hhalf labels L q) y = 0 := by
      unfold menuLabelMass
      apply Finset.sum_eq_zero
      intro i _
      cases i with
      | none =>
        exact if_neg (Ne.symm hn.1)
      | some i =>
        by_cases he : labels i.1 q i.2 = y
        · have hmem : i.2 ∉ menuRepresentativeSlots (labels i.1 q) (L i.1 q) :=
            fun hi => hn.2 i.1 (he ▸ (Finset.mem_filter.mp hi).2.1)
          simp only [weightedMenuSlotLabels,Option.elim_some,he,if_true,weightedMenuSlotLaw,localSlotMass,hmem,if_false]
        · exact if_neg he
    rw [hZero] at h
    exact (lt_irrefl 0) h
  · rintro (rfl | ⟨j,hj⟩)
    · exact (show (0:ℝ)<1/2 by norm_num).trans_le
        (weightedMenuSlotLaw_default_label_lower shares (fun j => (hs j).le) hhalf _ labels L q)
    · have hL : 0 < ((L j q).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨y,hj⟩
      exact (div_pos (hs j) hL).trans_le
        (weightedMenuSlotLaw_label_ge_share shares (fun j => (hs j).le) hhalf _ labels L q j (hCover j) hj)

variable [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableEq Y]

omit [Fintype J] [∀ j, Fintype (Experts j)] [MeasurableEq Y] in
theorem measurable_weightedMenuSlotLabels (default : Y) (labels : (j : J) → Q → Experts j → Y)
    (hl : ∀ j i, Measurable (fun q => labels j q i)) (s : WeightedMenuSlot Experts) :
    Measurable (fun q => weightedMenuSlotLabels default labels q s) := by
  cases s with
  | none => exact measurable_const
  | some s => exact hl s.1 s.2

theorem measurable_weightedMenuSlotLaw_mass (shares : J → ℝ) (hs : ∀ j, 0 ≤ shares j)
    (hhalf : ∑ j, shares j ≤ 1/2)
    (labels : (j : J) → Q → Experts j → Y) (L : J → Q → Finset Y)
    (hl : ∀ j i, Measurable (fun q => labels j q i))
    (hL : ∀ j, MeasurableSet {z : Q × Y | z.2 ∈ L j z.1}) (s : WeightedMenuSlot Experts) :
    Measurable (fun q => (weightedMenuSlotLaw shares hs hhalf labels L q).mass s) := by
  have hm (j) (i : Experts j) : Measurable (fun q => localSlotMass (shares j) (labels j q) (L j q) i) := by
    unfold localSlotMass
    exact Measurable.ite (measurableSet_menuRepresentativeSlot (labels j) (L j) (hl j) (hL j) i)
      (measurable_const.div (measurable_menuRepresentativeSlots_card (labels j) (L j) (hl j) (hL j)))
      measurable_const
  cases s with
  | none =>
    exact measurable_const.sub (Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun i _ => hm j i)))
  | some s => exact hm s.1 s.2

/-- Rounded simulation of a weighted menu on one common finite grid. -/
theorem exists_measurable_weightedMenuGrid (shares : J → ℝ) (hs : ∀ j, 0 ≤ shares j)
    (hhalf : ∑ j, shares j ≤ 1/2) (default : Y)
    (labels : (j : J) → Q → Experts j → Y) (L : J → Q → Finset Y)
    (hl : ∀ j i, Measurable (fun q => labels j q i))
    (hL : ∀ j, MeasurableSet {z : Q × Y | z.2 ∈ L j z.1}) (M : ℕ) :
    ∃ decode : Q → Fin M → Y, Measurable (fun qr : Q × Fin M => decode qr.1 qr.2) ∧
      ∀ q y, (M:ℝ)*menuLabelMass (weightedMenuSlotLabels default labels q)
        (weightedMenuSlotLaw shares hs hhalf labels L q) y-1 ≤
        (Fintype.card {a : Fin M // decode q a = y}:ℝ) :=
  exists_measurable_menu_grid (weightedMenuSlotLabels default labels)
    (weightedMenuSlotLaw shares hs hhalf labels L)
    (measurable_weightedMenuSlotLabels default labels hl)
    (measurable_weightedMenuSlotLaw_mass shares hs hhalf labels L hl hL) M

end Weighted
end
end LeanPapers.DirectSums.Risk
