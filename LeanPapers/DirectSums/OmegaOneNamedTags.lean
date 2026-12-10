import LeanPapers.DirectSums.OmegaOneStationarySplit
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The space of named countable structures in the example of Theorem A.5. -/

open scoped Ordinal Cardinal Classical

noncomputable section
namespace LeanPapers.DirectSums.OmegaOne

abbrev Node := Set.Iio Ω
abbrev Below (a : Ordinal.{0}) := {x : Node // x.val < a}

theorem omega0_lt_Ω : (ω : Ordinal.{0}) < Ω := by
  simpa only [Ω,Cardinal.ord_aleph] using (Ordinal.omega0_lt_omega_one : (ω : Ordinal.{0}) < ω₁)

theorem countableBelow {a : Ordinal.{0}} (ha : a < Ω) : Countable (Below a) := by
  have hc : a.card ≤ ℵ₀ :=
    le_of_not_gt (fun h => (not_le_of_gt (Cardinal.lt_ord.mp ha))
      (Cardinal.aleph0_lt_iff_aleph_one_le.mp h))
  have hI : Countable (Set.Iio a) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Ordinal.mk_Iio_ordinal,← Cardinal.lift_aleph0.{1,0}]
    exact Cardinal.lift_le.mpr hc
  letI := hI
  exact (show Function.Injective (fun x : Below a => (⟨x.val.val,x.property⟩ : Set.Iio a)) from
    fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : Set.Iio a => z.val) h))).countable

theorem exists_equivBelow {a : Ordinal.{0}} (hω : ω ≤ a) (ha : a < Ω) :
    Nonempty (ℕ ≃ Below a) := by
  letI := countableBelow ha
  let lift (n : ℕ) : Below a :=
    ⟨⟨(n : Ordinal.{0}),(Ordinal.natCast_lt_omega0 n).trans omega0_lt_Ω⟩,
      (Ordinal.natCast_lt_omega0 n).trans_le hω⟩
  have hl : Function.Injective lift := fun n m h =>
    Nat.cast_injective (congrArg (fun z : Below a => z.val.val) h)
  obtain ⟨down,hd⟩ := Countable.exists_injective_nat (Below a)
  exact Function.Embedding.antisymm ⟨lift,hl⟩ ⟨down,hd⟩

namespace NamedTags

abbrev Coordinate := (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ ℕ)
abbrev Tag := Coordinate → Bool

def identifier (t : Tag) (i k : ℕ) : Bool := t (.inl (i,k))
def before (t : Tag) (i j : ℕ) : Bool := t (.inr (.inl (i,j)))
def marked (t : Tag) (i : ℕ) : Bool := t (.inr (.inr i))

/-- The well order, stationary predicate, and distinct binary names on the
enumerated subset of the first uncountable ordinal. -/
def encode (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool)) (enumerate : ℕ → Node) : Tag
  | .inl (i,k) => names (enumerate i) k
  | .inr (.inl (i,j)) => decide ((enumerate i).val < (enumerate j).val)
  | .inr (.inr i) => decide ((enumerate i).val ∈ S)

def copy (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))
    (a : Ordinal.{0}) (e : ℕ ≃ Below a) : Tag :=
  encode S names (fun i => (e i).val)

def ValidAt (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))
    (t : Tag) (a : Ordinal.{0}) : Prop :=
  ω ≤ a ∧ a < Ω ∧ ∃ e : ℕ ≃ Below a, copy S names a e = t

def identifierSet (t : Tag) : Set (ℕ → Bool) := Set.range (identifier t)

def predecessorIdentifiers (t : Tag) (i : ℕ) : Set (ℕ → Bool) :=
  (identifier t) '' {j | before t j i = true}

def identifiersBelow (names : Node ↪ (ℕ → Bool)) (a : Ordinal.{0}) : Set (ℕ → Bool) :=
  names '' {x : Node | x.val < a}

theorem names_exist : Nonempty (Node ↪ (ℕ → Bool)) := by
  apply Cardinal.lift_mk_le'.mp
  have hc : #(ℕ → Bool) = 𝔠 := by
    rw [← Cardinal.power_def,Cardinal.mk_bool,Cardinal.mk_nat,Cardinal.two_power_aleph0]
  rw [Ordinal.mk_Iio_ordinal,hc]
  simp only [Cardinal.lift_uzero,OmegaOne.Ω,Cardinal.card_ord]
  exact Cardinal.lift_le.mpr Cardinal.aleph_one_le_continuum

variable (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))

@[simp] theorem identifier_copy (a : Ordinal.{0}) (e : ℕ ≃ Below a) (i : ℕ) :
    identifier (copy S names a e) i = names (e i).val := rfl

@[simp] theorem before_copy (a : Ordinal.{0}) (e : ℕ ≃ Below a) (i j : ℕ) :
    before (copy S names a e) i j = true ↔ (e i).val.val < (e j).val.val := by
  simp [before,copy,encode]

@[simp] theorem marked_copy (a : Ordinal.{0}) (e : ℕ ≃ Below a) (i : ℕ) :
    marked (copy S names a e) i = true ↔ (e i).val.val ∈ S := by
  simp [marked,copy,encode]

theorem identifierSet_copy (a : Ordinal.{0}) (e : ℕ ≃ Below a) :
    identifierSet (copy S names a e) = identifiersBelow names a := by
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(e i).val,(e i).property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,by rw [identifier_copy,hi]⟩

theorem predecessorIdentifiers_copy (a : Ordinal.{0}) (e : ℕ ≃ Below a) (i : ℕ) :
    predecessorIdentifiers (copy S names a e) i = identifiersBelow names (e i).val.val := by
  ext u
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(e j).val,(before_copy S names a e j i).1 hj,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hx' : x.val < a := hx.trans (e i).property
    obtain ⟨j,hj⟩ := e.surjective ⟨x,hx'⟩
    refine ⟨j,(before_copy S names a e j i).2 (by rw [hj]; exact hx),?_⟩
    rw [identifier_copy,hj]

theorem identifiersBelow_subset_iff {a b : Ordinal.{0}} (hb : b < Ω) :
    identifiersBelow names a ⊆ identifiersBelow names b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hab
    let β : Node := ⟨b,hb⟩
    obtain ⟨x,hx,hEq⟩ := h (show names β ∈ identifiersBelow names a from ⟨β,hab,rfl⟩)
    have h' : x.val < b := hx
    rw [names.injective hEq] at h'
    exact lt_irrefl b h'
  · intro hab
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx.trans_le hab,rfl⟩

theorem identifierSet_copy_subset_iff {a b : Ordinal.{0}}
    (e : ℕ ≃ Below a) (f : ℕ ≃ Below b) (hb : b < Ω) :
    identifierSet (copy S names a e) ⊆ identifierSet (copy S names b f) ↔ a ≤ b := by
  rw [identifierSet_copy,identifierSet_copy,identifiersBelow_subset_iff names hb]

/-- The matching predecessor in a longer tag has precisely the ordinal of
the earlier copy. Its marked bit therefore gives the label of that copy. -/
theorem identifierSet_eq_predecessors_iff {a b : Ordinal.{0}}
    (e : ℕ ≃ Below a) (f : ℕ ≃ Below b) (ha : a < Ω) (i : ℕ) :
    identifierSet (copy S names a e) = predecessorIdentifiers (copy S names b f) i ↔
      a = (f i).val.val := by
  rw [identifierSet_copy,predecessorIdentifiers_copy]
  constructor
  · intro h
    exact le_antisymm ((identifiersBelow_subset_iff names (f i).val.property).mp h.le)
      ((identifiersBelow_subset_iff names ha).mp h.ge)
  · intro h
    rw [h]

end NamedTags
end LeanPapers.DirectSums.OmegaOne
