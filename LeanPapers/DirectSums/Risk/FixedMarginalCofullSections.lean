import LeanPapers.DirectSums.Risk.CofullIdeal
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.MeasureTheory.Measure.Map

/-! The section ideal and the fixed-marginal same-transcript construction. -/

namespace LeanPapers.DirectSums.Risk

open Set Cardinal
open scoped Cardinal

/-- A set with countable sections in the first coordinate and sections
of size at most aleph one in the second coordinate. -/
def CofullSmall {K L : Type} (s : Set (K × L)) : Prop :=
  (∀ l : L, ((fun k => (k,l)) ⁻¹' s).Countable) ∧
  (∀ k : K, #((fun l => (k,l)) ⁻¹' s) ≤ ℵ₁)

private theorem card_iUnion_le_aleph_one {J L : Type}
    (hJ : #J ≤ ℵ₁) (f : J → Set L) (hf : ∀ j, #(f j) ≤ ℵ₁) :
    #(⋃ j, f j) ≤ ℵ₁ := by
  by_cases hNE : Nonempty J
  · letI := hNE
    calc
      _ ≤ #J * ⨆ j, #(f j) := Cardinal.mk_iUnion_le f
      _ ≤ ℵ₁ * ℵ₁ := mul_le_mul' hJ (ciSup_le hf)
      _ = ℵ₁ := by simp
  · letI := not_nonempty_iff.mp hNE
    simp

private theorem cofullSmall_empty {K L : Type} : CofullSmall (∅ : Set (K × L)) := by
  constructor <;> simp

private theorem cofullSmall_mono {K L : Type} {s t : Set (K × L)}
    (hst : s ⊆ t) (ht : CofullSmall t) : CofullSmall s :=
  ⟨fun l => (ht.1 l).mono (preimage_mono hst),
    fun k => (Cardinal.mk_le_mk_of_subset (preimage_mono hst)).trans (ht.2 k)⟩

private theorem cofullSmall_iUnion {K L : Type} (f : ℕ → Set (K × L))
    (hf : ∀ n, CofullSmall (f n)) : CofullSmall (⋃ n, f n) := by
  constructor
  · intro l
    rw [preimage_iUnion]
    exact countable_iUnion (fun i => (hf i).1 l)
  · intro k
    rw [preimage_iUnion]
    exact card_iUnion_le_aleph_one (by simpa using Cardinal.aleph0_lt_aleph_one.le)
      (fun i => (fun l => (k,l)) ⁻¹' f i) (fun i => (hf i).2 k)

/-- The countable/aleph-one section ideal on a product with a sufficiently
large second factor. Its measure is provided by `CofullIdeal.measure`. -/
def cofullSectionIdeal (K L : Type) [Nonempty K] (hL : ℵ₁ < #L) : CofullIdeal (K × L) where
  null := CofullSmall
  empty_mem := cofullSmall_empty
  mono := by
    intro s t hst ht
    exact cofullSmall_mono hst ht
  iUnion_mem := cofullSmall_iUnion
  univ_not_mem := by
    intro h
    have he := h.2 (Classical.arbitrary K)
    simp only [preimage_univ,Cardinal.mk_univ] at he
    exact hL.not_ge he

/-- Fewer than aleph two section-null sets do not cover the product. -/
theorem exists_outside_cofullSmall_family {J K L : Type} [Nonempty K] (hL : ℵ₁ < #L)
    (hJ : #J ≤ ℵ₁) (f : J → Set (K × L)) (hf : ∀ j, CofullSmall (f j)) :
    ∃ p : K × L, ∀ j, p ∉ f j := by
  let k := Classical.arbitrary K
  let U := ⋃ j, (fun l => (k,l)) ⁻¹' f j
  have hU : #U ≤ ℵ₁ :=
    card_iUnion_le_aleph_one hJ (fun j => (fun l => (k,l)) ⁻¹' f j) (fun j => (hf j).2 k)
  have hNe : U ≠ Set.univ := by
    intro he
    exact hL.not_ge (by simpa [he] using hU)
  have hMiss : ∃ l, l ∉ U := by
    by_contra! h
    exact hNe (eq_univ_of_forall h)
  obtain ⟨l,hl⟩ := hMiss
  exact ⟨(k,l),fun j h => hl (mem_iUnion.mpr ⟨j,h⟩)⟩

/-- Independent bijections of the two groups preserve the section ideal. -/
theorem cofullSmall_preimage_equiv {K L : Type} {s : Set (K × L)}
    (e : K ≃ K) (d : L ≃ L) (hs : CofullSmall s) :
    CofullSmall ((fun p => (e p.1,d p.2)) ⁻¹' s) := by
  constructor
  · intro l
    exact (hs.1 (d l)).preimage e.injective
  · intro k
    change #(d ⁻¹' ((fun l => (e k,l)) ⁻¹' s)) ≤ ℵ₁
    rw [Cardinal.mk_preimage_equiv]
    exact hs.2 (e k)

theorem cofullSmall_preimage_equiv_iff {K L : Type} {s : Set (K × L)}
    (e : K ≃ K) (d : L ≃ L) :
    CofullSmall ((fun p => (e p.1,d p.2)) ⁻¹' s) ↔ CofullSmall s := by
  constructor
  · intro h
    have h' := cofullSmall_preimage_equiv e.symm d.symm h
    convert h' using 1
    ext p
    simp
  · exact cofullSmall_preimage_equiv e d

theorem cofullSmall_singleton {K L : Type} (p : K × L) : CofullSmall ({p} : Set (K × L)) := by
  constructor
  · intro l
    exact (countable_singleton p).preimage (fun _ _ h => congrArg Prod.fst h)
  · intro k
    have h : ((fun l => (k,l)) ⁻¹' ({p} : Set (K×L))).Countable :=
      (countable_singleton p).preimage (fun _ _ h => congrArg Prod.snd h)
    exact (Cardinal.le_aleph0_iff_set_countable.mpr h).trans Cardinal.aleph0_lt_aleph_one.le

/-- The abelian group of finitely supported integer-valued functions on
a set of the given aleph cardinality. -/
abbrev CofullGroup (o : Ordinal.{0}) := (ℵ_ o : Cardinal).out →₀ ℤ

theorem cofullGroup_card (o : Ordinal.{0}) : #(CofullGroup o) = ℵ_ o := by
  have h : Infinite (ℵ_ o : Cardinal).out :=
    Cardinal.aleph0_le_mk_iff.mp (by rw [Cardinal.mk_out]; exact Cardinal.aleph0_le_aleph _)
  rw [CofullGroup,Cardinal.mk_finsupp_of_infinite,Cardinal.mk_out,Cardinal.mk_int,
    max_eq_left (Cardinal.aleph0_le_aleph _)]

/-- The concrete pair of groups in the fixed-marginal construction. -/
abbrev CofullK := CofullGroup 1
abbrev CofullL := CofullGroup 2

theorem cofullK_card : #CofullK = ℵ₁ := cofullGroup_card 1

theorem cofullL_large : ℵ₁ < #CofullL := by
  rw [CofullL,cofullGroup_card,Cardinal.aleph_lt_aleph]
  exact one_lt_two

/-- A fully specified proper section ideal on the concrete two groups. -/
def fixedMarginalCofullIdeal : CofullIdeal (CofullK × CofullL) :=
  cofullSectionIdeal CofullK CofullL cofullL_large

private def translateRight {G : Type*} [AddCommGroup G] (a : G) : G ≃ G where
  toFun x := x+a
  invFun x := x-a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a

private def subtractFrom {G : Type*} [AddCommGroup G] (a : G) : G ≃ G where
  toFun x := a-x
  invFun x := a-x
  left_inv x := sub_sub_cancel a x
  right_inv x := sub_sub_cancel a x

theorem cofullSmall_translate_iff {K L : Type} [AddCommGroup K] [AddCommGroup L]
    (a : K × L) (s : Set (K × L)) :
    CofullSmall ((fun x : K × L => x+a) ⁻¹' s) ↔ CofullSmall s :=
  cofullSmall_preimage_equiv_iff (translateRight a.1) (translateRight a.2)

theorem cofullSmall_subtractFrom_iff {K L : Type} [AddCommGroup K] [AddCommGroup L]
    (a : K × L) (s : Set (K × L)) :
    CofullSmall ((fun x : K × L => a-x) ⁻¹' s) ↔ CofullSmall s :=
  cofullSmall_preimage_equiv_iff (subtractFrom a.1) (subtractFrom a.2)

/-- Ordinary translation targets are measurable for the section-ideal
sigma algebra. -/
theorem cofullSection_measurable_translate {K L : Type}
    [AddCommGroup K] [AddCommGroup L] (hL : ℵ₁ < #L) (a : K × L) :
    letI := (cofullSectionIdeal K L hL).space
    Measurable (fun x : K × L => x + a) := by
  let I := cofullSectionIdeal K L hL
  letI := I.space
  intro s hs
  apply (I.measurable_space_iff _).mpr
  rcases (I.measurable_space_iff _).mp hs with h | h
  · exact Or.inl ((cofullSmall_translate_iff a s).mpr h)
  · exact Or.inr ((cofullSmall_translate_iff a sᶜ).mpr h)

/-- The input probability is invariant under translations of the group. -/
theorem cofullSection_measurePreserving_translate {K L : Type}
    [AddCommGroup K] [AddCommGroup L] (hL : ℵ₁ < #L) (a : K × L) :
    let I := cofullSectionIdeal K L hL
    letI := I.space
    MeasureTheory.MeasurePreserving (fun x : K × L => x+a) I.measure I.measure := by
  intro I
  letI := I.space
  have hm := cofullSection_measurable_translate hL a
  refine ⟨hm,?_⟩
  ext s hs
  rw [MeasureTheory.Measure.map_apply hm hs]
  rcases (I.measurable_space_iff _).mp hs with h | h
  · rw [(I.measure_eq_zero_iff _).mpr h,
      (I.measure_eq_zero_iff _).mpr ((cofullSmall_translate_iff a s).mpr h)]
  · exact (I.measure_eq_one_of_compl_null ((cofullSmall_translate_iff a sᶜ).mpr h)).trans
      (I.measure_eq_one_of_compl_null h).symm

/-- The horizontal distinguished set of constant targets. -/
def cofullConstantTargets (K L : Type) [Zero L] : Set (K × L) := {p | p.2 = 0}

theorem cofullConstantTargets_card (K L : Type) [Zero L] :
    #(cofullConstantTargets K L) = #K := by
  let e : (cofullConstantTargets K L) ≃ K :=
    ⟨fun p => p.val.1,fun k => ⟨(k,0),rfl⟩,fun ⟨p,hp⟩ => Subtype.ext
      (Prod.ext rfl hp.symm),fun _ => rfl⟩
  exact e.cardinal_eq

theorem cofullConstantTargets_not_small {K L : Type} [Zero L] (hK : ℵ₀ < #K) :
    ¬CofullSmall (cofullConstantTargets K L) := by
  intro h
  have he := Cardinal.le_aleph0_iff_set_countable.mpr (h.1 0)
  rw [show (fun k => (k,0)) ⁻¹' cofullConstantTargets K L = Set.univ by ext; simp [cofullConstantTargets],
    Cardinal.mk_univ] at he
  exact hK.not_ge he

/-- Every countable subset is in the section ideal. -/
theorem cofullSmall_of_countable {K L : Type} {s : Set (K × L)} (h : s.Countable) :
    CofullSmall s :=
  ⟨fun _ => h.preimage (fun _ _ he => congrArg Prod.fst he),fun _ =>
    (Cardinal.le_aleph0_iff_set_countable.mpr
      (h.preimage (fun _ _ he => congrArg Prod.snd he))).trans Cardinal.aleph0_lt_aleph_one.le⟩

/-- At cardinality aleph one, the constant targets can be ordered so
that the entire prefix through any target is section-null. -/
theorem cofullConstantTargets_countable_prefixes {K L : Type} [Zero L]
    (hK : #K = ℵ₁) :
    ∃ e : cofullConstantTargets K L ≃ (Cardinal.ord (ℵ₁ : Cardinal.{0})).ToType,
      ∀ t, CofullSmall (Subtype.val '' {u | e u ≤ e t} : Set (K × L)) := by
  let T := cofullConstantTargets K L
  let o := Cardinal.ord (ℵ₁ : Cardinal.{0})
  have he : #T = #o.ToType := by
    rw [cofullConstantTargets_card K L,hK,Cardinal.mk_toType,Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  letI : LinearOrder o.ToType := linearOrder_toType o
  letI : IsWellOrder o.ToType (fun x y => x < y) := by
    change IsWellOrder o.out.α o.out.r
    exact o.out.wo
  refine ⟨e,fun t => cofullSmall_of_countable ?_⟩
  have ho : Ordinal.typein (· < ·) (e t) < o :=
    (Ordinal.typein_lt_type (· < ·) (e t)).trans_eq (Ordinal.type_toType o)
  have hSmall : #(Set.Iio (e t)) < ℵ₁ := by
    change #{y : o.ToType // y < e t} < ℵ₁
    rw [← Ordinal.card_typein (r := (· < ·)) (e t)]
    exact Cardinal.lt_ord.mp ho
  have hPre : (Set.Iic (e t)).Countable := by
    have hCount := (Cardinal.countable_iff_lt_aleph_one _).mpr hSmall
    apply (hCount.insert (e t)).mono
    intro x hx
    obtain h | h := lt_or_eq_of_le (Set.mem_Iic.mp hx)
    · exact Or.inr h
    · exact Or.inl h
  exact (hPre.preimage e.injective).image Subtype.val

/-- Given the conull training sets for all constant and translation
targets, one repeated ordinary record is accepted by both of them. -/
theorem exists_cofull_same_transcript {K L : Type} [AddCommGroup K] [AddCommGroup L]
    (hKlo : ℵ₀ < #K) (hKhi : #K ≤ ℵ₁) (hL : ℵ₁ < #L)
    (Q : cofullConstantTargets K L → Set (K × L)) (P : K × L → Set (K × L))
    (hQ : ∀ t, CofullSmall (Q t)ᶜ) (hP : ∀ s, CofullSmall (P s)ᶜ) :
    ∃ (t : cofullConstantTargets K L) (s x : K × L), x ∈ Q t ∧ x ∈ P s ∧ x+s = t := by
  let T := cofullConstantTargets K L
  let bad (t : T) : Set (K × L) := (fun s => t.val-s) ⁻¹' (Q t)ᶜ
  have hb (t : T) : CofullSmall (bad t) :=
    (cofullSmall_subtractFrom_iff t.val _).mpr (hQ t)
  obtain ⟨s,hs⟩ := exists_outside_cofullSmall_family hL
    ((cofullConstantTargets_card K L).trans_le hKhi) bad hb
  let S := (fun x : K × L => x+s) ⁻¹' T
  have hNot : ¬CofullSmall S := fun h => cofullConstantTargets_not_small hKlo
    ((cofullSmall_translate_iff s T).mp h)
  have hJoin : (S ∩ P s).Nonempty := by
    by_contra! hn
    apply hNot
    apply cofullSmall_mono _ (hP s)
    intro x hx hp
    have hm : x ∈ S ∩ P s := ⟨hx,hp⟩
    simp [hn] at hm
  obtain ⟨x,hx,hxP⟩ := hJoin
  let t : T := ⟨x+s,hx⟩
  refine ⟨t,s,x,?_ ,hxP,rfl⟩
  have h := hs t
  change ¬(x+s-s ∉ Q t) at h
  simpa using h

end LeanPapers.DirectSums.Risk
