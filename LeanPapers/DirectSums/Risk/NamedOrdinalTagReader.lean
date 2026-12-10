import LeanPapers.DirectSums.OmegaOneNamedTags
import LeanPapers.DirectSums.Risk.OrderedTagLearner

/-! Borel comparison and predecessor-bit decoding for the actual named
ordinal tags in Theorem A.5. -/

open Set MeasureTheory
open scoped Ordinal Classical

noncomputable section

namespace LeanPapers.DirectSums.OmegaOne.NamedTags

open LeanPapers.DirectSums.Risk

theorem namedTags_standardBorel : StandardBorelSpace Tag := inferInstance

/-- A coded label is either a tag or a constant Boolean name with the bit flag. -/
private def labelCodeSet : Set (Tag × Bool) := {z | z.2 = false ∨ ∃ b : Bool, z.1 = fun _ => b}

private def labelCode : Tag ⊕ Bool ≃ᵐ labelCodeSet where
  toFun := Sum.elim (fun t => ⟨(t,false),Or.inl rfl⟩) (fun b => ⟨((fun _ => b),true),Or.inr ⟨b,rfl⟩⟩)
  invFun z := if z.val.2 then Sum.inr (z.val.1 (.inl (0,0))) else Sum.inl z.val.1
  left_inv z := by cases z <;> rfl
  right_inv z := by
    apply Subtype.ext
    obtain ⟨⟨t,b⟩,hz⟩ := z
    cases b with
    | false => rfl
    | true =>
      obtain ⟨b,hb⟩ := hz.resolve_left (by simp)
      change t = (fun _ => b) at hb
      subst t
      rfl
  measurable_toFun := Measurable.sumElim
    ((measurable_id.prodMk measurable_const).subtype_mk)
    ((measurable_pi_iff.mpr (fun _ => measurable_id)).prodMk (measurable_const (a := true))).subtype_mk
  measurable_invFun := by
    have h₁ : Measurable (fun z : labelCodeSet => z.val.1) := measurable_fst.comp measurable_subtype_coe
    have h₂ : Measurable (fun z : labelCodeSet => z.val.2) := measurable_snd.comp measurable_subtype_coe
    exact Measurable.ite (h₂ (measurableSet_singleton true))
      (measurable_inr.comp ((measurable_pi_apply (.inl (0,0) : Coordinate)).comp h₁))
      (measurable_inl.comp h₁)

/-- The tags and the two bit labels form a standard Borel disjoint union. -/
theorem tagLabels_standardBorel : StandardBorelSpace (Tag ⊕ Bool) := by
  have hs : MeasurableSet labelCodeSet := by
    have hm : labelCodeSet = Prod.snd ⁻¹' {false} ∪
        ⋃ b : Bool, Prod.fst ⁻¹' Set.singleton (fun _ : Coordinate => b) := by
      ext z
      simp [labelCodeSet,Set.singleton]
    rw [hm]
    exact (measurable_snd (measurableSet_singleton false)).union
      (MeasurableSet.iUnion (fun _ => measurable_fst (measurableSet_singleton _)))
  letI : StandardBorelSpace labelCodeSet := hs.standardBorel
  letI : TopologicalSpace labelCodeSet := (upgradeStandardBorel labelCodeSet).toTopologicalSpace
  letI : PolishSpace labelCodeSet := (upgradeStandardBorel labelCodeSet).toPolishSpace
  let τ : TopologicalSpace (Tag ⊕ Bool) := TopologicalSpace.induced labelCode (inferInstance : TopologicalSpace labelCodeSet)
  have hτ : @PolishSpace (Tag ⊕ Bool) τ := labelCode.toEquiv.polishSpace_induced
  refine ⟨τ, ⟨?_⟩, hτ⟩
  change _ = @borel (Tag ⊕ Bool)
    (TopologicalSpace.induced labelCode (upgradeStandardBorel labelCodeSet).toTopologicalSpace)
  rw [borel_comap,← eq_borel_upgradeStandardBorel labelCodeSet]
  exact labelCode.measurableEmbedding.comap_eq.symm

private theorem measurable_nameEq (i j : ℕ) :
    MeasurableSet {v : Tag × Tag | identifier v.1 i = identifier v.2 j} := by
  have h₁ : Measurable (fun v : Tag × Tag => identifier v.1 i) :=
    measurable_pi_iff.mpr (fun k => (measurable_pi_apply (.inl (i,k) : Coordinate)).comp measurable_fst)
  have h₂ : Measurable (fun v : Tag × Tag => identifier v.2 j) :=
    measurable_pi_iff.mpr (fun k => (measurable_pi_apply (.inl (j,k) : Coordinate)).comp measurable_snd)
  exact measurableSet_eq_fun h₁ h₂

private theorem measurable_beforeSecond (j k : ℕ) :
    MeasurableSet {v : Tag × Tag | before v.2 j k = true} := by
  have h : Measurable (fun v : Tag × Tag => before v.2 j k) :=
    (measurable_pi_apply (.inr (.inl (j,k)) : Coordinate)).comp measurable_snd
  exact h (measurableSet_singleton true)

private theorem forallNat_measurableSet {A : Type*} [MeasurableSpace A] {P : ℕ → A → Prop}
    (h : ∀ i, MeasurableSet {a | P i a}) : MeasurableSet {a | ∀ i, P i a} := by
  rw [show {a | ∀ i, P i a} = ⋂ i, {a | P i a} by ext a; simp]
  exact MeasurableSet.iInter h

private theorem existsNat_measurableSet {A : Type*} [MeasurableSpace A] {P : ℕ → A → Prop}
    (h : ∀ i, MeasurableSet {a | P i a}) : MeasurableSet {a | ∃ i, P i a} := by
  rw [show {a | ∃ i, P i a} = ⋃ i, {a | P i a} by ext a; simp]
  exact MeasurableSet.iUnion h

private theorem idSubset_iff (v : Tag × Tag) :
    identifierSet v.1 ⊆ identifierSet v.2 ↔ ∀ i, ∃ j, identifier v.1 i = identifier v.2 j := by
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := h (mem_range_self i)
    exact ⟨j,hj.symm⟩
  · rintro h _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,hj.symm⟩

private theorem measurable_idSubset : MeasurableSet {v : Tag × Tag | identifierSet v.1 ⊆ identifierSet v.2} := by
  simpa only [idSubset_iff] using forallNat_measurableSet (fun i => existsNat_measurableSet (measurable_nameEq i))

private theorem matchPredecessor_iff (v : Tag × Tag) (k : ℕ) :
    identifierSet v.1 = predecessorIdentifiers v.2 k ↔
      (∀ i, ∃ j, before v.2 j k = true ∧ identifier v.1 i = identifier v.2 j) ∧
      (∀ j, before v.2 j k = true → ∃ i, identifier v.1 i = identifier v.2 j) := by
  constructor
  · intro h
    refine ⟨fun i => ?_,fun j hj => ?_⟩
    · obtain ⟨j,hj,hm⟩ := h.le (mem_range_self i)
      exact ⟨j,hj,hm.symm⟩
    · exact h.ge ⟨j,hj,rfl⟩
  · rintro ⟨h₁,h₂⟩
    apply Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj,h⟩ := h₁ i
      exact ⟨j,hj,h.symm⟩
    · rintro _ ⟨j,hj,rfl⟩
      exact h₂ j hj

private theorem measurable_matchPredecessor (k : ℕ) :
    MeasurableSet {v : Tag × Tag | identifierSet v.1 = predecessorIdentifiers v.2 k} := by
  have h₁ : MeasurableSet {v : Tag × Tag | ∀ i, ∃ j,
      before v.2 j k = true ∧ identifier v.1 i = identifier v.2 j} :=
    forallNat_measurableSet (fun i => existsNat_measurableSet
      (fun j => (measurable_beforeSecond j k).inter (measurable_nameEq i j)))
  have h₂ : MeasurableSet {v : Tag × Tag | ∀ j,
      before v.2 j k = true → ∃ i, identifier v.1 i = identifier v.2 j} := by
    apply forallNat_measurableSet
    intro j
    have he : {a : Tag × Tag | before a.2 j k = true → ∃ i, identifier a.1 i = identifier a.2 j} =
        {a | before a.2 j k = true}ᶜ ∪ {a | ∃ i, identifier a.1 i = identifier a.2 j} := by
      ext a
      exact imp_iff_not_or
    rw [he]
    exact (measurable_beforeSecond j k).compl.union (existsNat_measurableSet (fun i => measurable_nameEq i j))
  simpa only [matchPredecessor_iff] using h₁.inter h₂

def namedTagLe (v : Tag × Tag) : Bool := decide (identifierSet v.1 ⊆ identifierSet v.2)

def namedTagPredecessorBit (v : Tag × Tag) : Bool := decide
  (∃ k, identifierSet v.2 = predecessorIdentifiers v.1 k ∧ marked v.1 k = true)

theorem namedTagLe_measurable : Measurable namedTagLe := by
  apply measurable_to_bool
  simpa only [preimage,mem_singleton_iff,namedTagLe,decide_eq_true_eq] using measurable_idSubset

theorem namedTagPredecessorBit_measurable : Measurable namedTagPredecessorBit := by
  apply measurable_to_bool
  simp only [preimage,mem_singleton_iff,namedTagPredecessorBit,decide_eq_true_eq]
  apply existsNat_measurableSet
  intro k
  have h : MeasurableSet {v : Tag × Tag | identifierSet v.2 = predecessorIdentifiers v.1 k} :=
    measurable_swap (measurable_matchPredecessor k)
  have hm : MeasurableSet {v : Tag × Tag | marked v.1 k = true} :=
    have h' : Measurable (fun v : Tag × Tag => marked v.1 k) :=
      (measurable_pi_apply (.inr (.inr k) : Coordinate)).comp measurable_fst
    h' (measurableSet_singleton true)
  exact h.inter hm

variable (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))

def validTags : Set Tag := {t | ∃ a, ValidAt S names t a}

def tagHeight (t : Tag) : Ordinal.{0} :=
  if ht : ∃ a, ValidAt S names t a then ht.choose else 0

def tagBit (t : Tag) : Bool := decide (tagHeight S names t ∈ S)

theorem validAt_tagHeight {t : Tag} (ht : t ∈ validTags S names) : ValidAt S names t (tagHeight S names t) := by
  change ∃ a, ValidAt S names t a at ht
  simpa only [tagHeight,dif_pos ht] using ht.choose_spec

theorem validAt_unique {t : Tag} {a b : Ordinal.{0}}
    (h₁ : ValidAt S names t a) (h₂ : ValidAt S names t b) : a = b := by
  obtain ⟨_,ha,e,rfl⟩ := h₁
  obtain ⟨_,hb,f,hf⟩ := h₂
  exact le_antisymm ((identifierSet_copy_subset_iff S names e f hb).mp (hf ▸ Subset.rfl))
    ((identifierSet_copy_subset_iff S names f e ha).mp (hf ▸ Subset.rfl))

theorem tagBit_copy {a : Ordinal.{0}} (hω : ω ≤ a) (ha : a < Ω) (e : ℕ ≃ Below a) :
    tagBit S names (copy S names a e) = true ↔ a ∈ S := by
  have ht : ValidAt S names (copy S names a e) a := ⟨hω,ha,e,rfl⟩
  rw [tagBit,decide_eq_true_eq,validAt_unique S names (validAt_tagHeight S names ⟨a,ht⟩) ht]

/-- The actual named countable structures implement the product learner's
two Borel tests. No measurability of the ordinal height is required. -/
def orderedReader : OrderedTagReader (validTags S names) (tagBit S names) (tagHeight S names) where
  leTag := namedTagLe
  predecessorBit := namedTagPredecessorBit
  measurable_leTag := namedTagLe_measurable
  measurable_predecessorBit := namedTagPredecessorBit_measurable
  leTag_spec := by
    intro a b ha hb
    obtain ⟨_,_,e,he⟩ := validAt_tagHeight S names ha
    obtain ⟨_,hB,f,hf⟩ := validAt_tagHeight S names hb
    rw [namedTagLe,decide_eq_true_eq]
    simpa only [he,hf] using identifierSet_copy_subset_iff S names e f hB
  predecessorBit_spec := by
    intro top low hTop hLow hlt
    obtain ⟨_,hT,e,he⟩ := validAt_tagHeight S names hTop
    obtain ⟨_,hL,f,hf⟩ := validAt_tagHeight S names hLow
    let a := tagHeight S names low
    let b := tagHeight S names top
    have he' : copy S names b e = top := he
    have hTopo : tagHeight S names low ∈ Set.Iio Ω := hlt.trans hT
    let x : Below b := ⟨⟨a,hTopo⟩,hlt⟩
    obtain ⟨j,hj⟩ := e.surjective x
    have hEq (k) : identifierSet low = predecessorIdentifiers top k ↔ a = (e k).val.val := by
      simpa only [he,hf] using identifierSet_eq_predecessors_iff S names f e hL k
    rw [Bool.eq_iff_iff,namedTagPredecessorBit,decide_eq_true_eq,tagBit,decide_eq_true_eq]
    constructor
    · rintro ⟨k,hk,hm⟩
      have hM := (marked_copy S names b e k).mp (by simpa only [he'] using hm)
      simpa only [← (hEq k).mp hk] using hM
    · intro hm
      have hX : (e j).val.val = a := congrArg (fun u : Below b => u.val.val) hj
      refine ⟨j,(hEq j).mpr hX.symm,?_⟩
      have hM := (marked_copy S names b e j).mpr (hX.symm ▸ hm)
      simpa only [he'] using hM
  sameHeight := fun _ _ h => by rw [tagBit,tagBit,h]

end LeanPapers.DirectSums.OmegaOne.NamedTags
