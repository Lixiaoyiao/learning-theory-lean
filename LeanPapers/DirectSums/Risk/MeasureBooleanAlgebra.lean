import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import LeanPapers.DirectSums.Risk.RandomCoordinateSupport

/-! The measure algebra of measurable events modulo equality almost everywhere. -/

namespace LeanPapers.DirectSums.Risk

open Set Filter MeasureTheory Function
open scoped Classical
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An event modulo its null symmetric differences, with a measurable representative. -/
def MeasurableEventGerm (μ : Measure Ω) :=
  {g : Germ (ae μ) Prop // ∃ A : Set Ω, MeasurableSet A ∧ (Germ.ofFun A : Germ (ae μ) Prop) = g}

namespace MeasurableEventGerm

variable {μ : Measure Ω}

/-- The germ of a measurable set. -/
def ofSet (A : Set Ω) (hA : MeasurableSet A) : MeasurableEventGerm μ :=
  ⟨Germ.ofFun A,A,hA,rfl⟩

private theorem repr (a : MeasurableEventGerm μ) :
    ∃ A : Set Ω, ∃ hA : MeasurableSet A, ofSet A hA = a := by
  obtain ⟨A,hA,he⟩ := a.property
  exact ⟨A,hA,Subtype.ext he⟩

instance : DistribLattice (MeasurableEventGerm μ) :=
  Subtype.distribLattice
    (by rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩; exact ⟨A ∪ B,hA.union hB,rfl⟩)
    (by rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩; exact ⟨A ∩ B,hA.inter hB,rfl⟩)

instance : BoundedOrder (MeasurableEventGerm μ) where
  bot := ofSet ∅ MeasurableSet.empty
  top := ofSet univ MeasurableSet.univ
  bot_le a := by
    change (⊥ : Germ (ae μ) Prop) ≤ a.val
    exact bot_le
  le_top a := by
    change a.val ≤ (⊤ : Germ (ae μ) Prop)
    exact le_top

theorem ofSet_le_iff {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ofSet A hA : MeasurableEventGerm μ) ≤ ofSet B hB ↔ A ≤ᵐ[μ] B := Germ.coe_le

private instance : ComplementedLattice (MeasurableEventGerm μ) where
  exists_isCompl := by
    intro a
    obtain ⟨A,hA,rfl⟩ := repr a
    refine ⟨ofSet Aᶜ hA.compl,?_,?_⟩
    · apply disjoint_iff_inf_le.mpr
      change (ofSet (A ∩ Aᶜ) (hA.inter hA.compl) : MeasurableEventGerm μ) ≤ ofSet ∅ MeasurableSet.empty
      exact (ofSet_le_iff _ _).mpr (Eventually.of_forall (fun x hx => (hx.2 hx.1).elim))
    · apply codisjoint_iff_le_sup.mpr
      change (ofSet univ MeasurableSet.univ : MeasurableEventGerm μ) ≤ ofSet (A ∪ Aᶜ) (hA.union hA.compl)
      exact (ofSet_le_iff _ _).mpr (Eventually.of_forall (fun x _ => em (x ∈ A)))

instance : BooleanAlgebra (MeasurableEventGerm μ) :=
  DistribLattice.booleanAlgebraOfComplemented _

private theorem exists_isLUB_eventGerm [SFinite μ] (T : Set (MeasurableEventGerm μ)) :
    ∃ sup : MeasurableEventGerm μ, IsLUB T sup := by
  let C : Set (Set Ω) := {A | ∃ (hA : MeasurableSet A), (ofSet A hA : MeasurableEventGerm μ) ∈ T}
  have hC (A : Set Ω) (hAC : A ∈ C) : MeasurableSet A := hAC.choose
  obtain ⟨D,hDC,hD,hCover⟩ := μ.exists_ae_subset_biUnion_countable hC
  have hUnion : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion hD (fun A hAD => hC A (hDC hAD))
  refine ⟨ofSet (⋃₀ D) hUnion,?_,?_⟩
  · intro a ha
    obtain ⟨A,hA,rfl⟩ := repr a
    exact (ofSet_le_iff _ _).mpr (hCover A ⟨hA,ha⟩)
  · intro a ha
    obtain ⟨A,hA,rfl⟩ := repr a
    apply (ofSet_le_iff _ _).mpr
    have hPart (B : D) : (B : Set Ω) ≤ᵐ[μ] A := by
      obtain ⟨hB,hBt⟩ := hDC B.property
      exact (ofSet_le_iff _ _).mp (ha hBt)
    letI : Countable D := hD.to_subtype
    have hEvery : ∀ᵐ x ∂μ, ∀ B : D, x ∈ (B : Set Ω) → x ∈ A := ae_all_iff.mpr hPart
    filter_upwards [hEvery] with x hx
    intro hm
    obtain ⟨B,hBD,hxB⟩ := mem_sUnion.mp hm
    exact hx ⟨B,hBD⟩ hxB

instance [SFinite μ] : SupSet (MeasurableEventGerm μ) :=
  ⟨fun T => Classical.choose (exists_isLUB_eventGerm T)⟩

instance [SFinite μ] : CompleteBooleanAlgebra (MeasurableEventGerm μ) where
  __ := (inferInstance : BooleanAlgebra (MeasurableEventGerm μ))
  __ := completeLatticeOfSup _ (fun T => Classical.choose_spec (exists_isLUB_eventGerm T))

theorem ofSet_eq_bot_iff {A : Set Ω} (hA : MeasurableSet A) :
    (ofSet A hA : MeasurableEventGerm μ) = ⊥ ↔ μ A = 0 := by
  rw [← le_bot_iff, show (⊥ : MeasurableEventGerm μ) = ofSet ∅ MeasurableSet.empty from rfl, ofSet_le_iff]
  change (∀ᵐ x ∂μ, x ∈ A → x ∈ (∅ : Set Ω)) ↔ μ A = 0
  rw [ae_iff,show {x | ¬ (x ∈ A → x ∈ (∅ : Set Ω))} = A by ext x; simp]

instance [IsProbabilityMeasure μ] : Nontrivial (MeasurableEventGerm μ) := by
  refine ⟨⟨⊤,⊥,?_⟩⟩
  intro he
  have hz : μ univ = 0 := (ofSet_eq_bot_iff (μ := μ) MeasurableSet.univ).mp he
  rw [measure_univ] at hz
  exact one_ne_zero hz

/-- Countable chain condition of the probability algebra. -/
theorem countable_antichain {J : Type*} [SFinite μ] (p : J → MeasurableEventGerm μ)
    (hPositive : ∀ j, p j ≠ ⊥) (hDisjoint : Pairwise (Disjoint on p)) : Countable J := by
  choose A hA he using fun j => repr (p j)
  have hP (j : J) : 0 < μ (A j) :=
    pos_iff_ne_zero.mpr (fun hz => hPositive j ((he j).symm.trans ((ofSet_eq_bot_iff _).mpr hz)))
  have hD : Pairwise (AEDisjoint μ on A) := by
    intro i j hij
    have hd := (disjoint_iff_inf_le.mp (hDisjoint hij))
    rw [← he i,← he j] at hd
    have hz : μ (A i ∩ A j) = 0 := (ofSet_eq_bot_iff ((hA i).inter (hA j))).mp
      (le_bot_iff.mp hd)
    exact hz
  have hC := Measure.countable_meas_pos_of_disjoint_iUnion₀ (fun j => (hA j).nullMeasurableSet) hD
  rw [show {j | 0 < μ (A j)} = univ from eq_univ_of_forall hP] at hC
  exact countable_univ_iff.mp hC

/-- A countable sequence of Boolean event values has measurable representatives on one
countable subproduct. This applies to the Boolean values of the bits of a real code. -/
theorem exists_countable_coordinate_representatives {I K : Type*} {X : I → Type*}
    [Countable K] [∀ i, MeasurableSpace (X i)]
    {ν : Measure ((i : I) → X i)} (a : K → MeasurableEventGerm ν) :
    ∃ S : Set I, S.Countable ∧
      ∃ B : K → Set ((i : S) → X i), ∃ hB : ∀ k, MeasurableSet (B k),
        ∀ k, ofSet (S.restrict ⁻¹' B k)
          ((hB k).preimage (measurable_pi_iff.mpr (fun i : S => measurable_pi_apply i.val))) = a k := by
  choose A hA ha using fun k => repr (a k)
  choose T hT C hC hEq using fun k => measurableSet_eq_preimage_countable_coordinates (hA k)
  let S : Set I := ⋃ k, T k
  let project (k : K) : ((i : S) → X i) → ((i : T k) → X i) :=
    Set.restrict₂ (subset_iUnion T k)
  let B (k : K) := project k ⁻¹' C k
  have hP (k : K) : Measurable (project k) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨j,subset_iUnion T k j.property⟩ : S)
  refine ⟨S,Set.countable_iUnion hT,B,fun k => (hC k).preimage (hP k),fun k => ?_⟩
  have H : S.restrict ⁻¹' B k = A k := hEq k
  apply Subtype.ext
  exact (congrArg Germ.ofFun H).trans (congrArg Subtype.val (ha k))

end MeasurableEventGerm
end
end LeanPapers.DirectSums.Risk
