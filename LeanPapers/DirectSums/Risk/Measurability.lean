import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Data.Set.Countable

/-! Measurable singletons alone do not justify grouping arbitrary labels by equality. -/

namespace LeanPapers.DirectSums.Risk

open Set

/-- The sigma algebra consisting of countable sets and their complements. -/
@[reducible] def countableCocountable (α : Type*) : MeasurableSpace α where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl s hs := by simpa only [compl_compl, or_comm] using hs
  measurableSet_iUnion f hf := by
    classical
    by_cases h : ∀ n, (f n).Countable
    · exact Or.inl (countable_iUnion h)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr (((hf i).resolve_left hi).mono (compl_subset_compl.mpr (subset_iUnion f i)))

theorem countableCocountable_injective_measurable {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) : @Measurable X Y (countableCocountable X) (countableCocountable Y) f := by
  intro s hs
  rcases hs with hs | hs
  · exact Or.inl (hs.preimage hf)
  · exact Or.inr (hs.preimage hf)

/-- A pair of measurable concepts with a nonmeasurable agreement event, although
all label singletons are measurable. This is an obstruction to pointwise posterior
grouping in the absence of a suitable equality-measurability assumption. -/
theorem countableCocountable_nonmeasurable_agreement (U : Type*) [Uncountable U] :
    (∀ y : (Bool × U) × Bool,
      @MeasurableSet _ (countableCocountable ((Bool × U) × Bool)) {y}) ∧
    ∃ f g : (Bool × U) → (Bool × U) × Bool,
      @Measurable _ _ (countableCocountable (Bool × U)) (countableCocountable ((Bool × U) × Bool)) f ∧
      @Measurable _ _ (countableCocountable (Bool × U)) (countableCocountable ((Bool × U) × Bool)) g ∧
      ¬ @MeasurableSet _ (countableCocountable (Bool × U)) {x | f x = g x} := by
  refine ⟨fun _ => Or.inl (countable_singleton _), ?_⟩
  let f (x : Bool × U) := (x, false)
  let g (x : Bool × U) := (x, x.1)
  refine ⟨f, g, countableCocountable_injective_measurable ?_,
    countableCocountable_injective_measurable ?_, ?_⟩
  · intro a b h
    exact congrArg Prod.fst h
  · intro a b h
    exact congrArg Prod.fst h
  · rintro (hf | hg)
    · have h := hf.preimage (f := fun y : U => (false, y)) (fun _ _ e => congrArg Prod.snd e)
      have hfull : (fun y : U => (false, y)) ⁻¹' {x | f x = g x} = univ := by ext y; simp [f, g]
      rw [hfull] at h
      exact not_countable_univ h
    · have h := hg.preimage (f := fun y : U => (true, y)) (fun _ _ e => congrArg Prod.snd e)
      have hfull : (fun y : U => (true, y)) ⁻¹' {x | f x = g x}ᶜ = univ := by ext y; simp [f, g]
      rw [hfull] at h
      exact not_countable_univ h

end LeanPapers.DirectSums.Risk
