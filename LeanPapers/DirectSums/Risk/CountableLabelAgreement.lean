import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Pairwise agreement under countably supported label laws. -/

open MeasureTheory

namespace LeanPapers.DirectSums.Risk

/-- Measurable singletons imply completed measurability of agreement if one
of the two label maps is almost surely supported on a countable set. -/
theorem nullMeasurable_agreement_of_countable_labels {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    {s : Set Y} (hs : s.Countable) (hsupp : ∀ᵐ x ∂μ, f x ∈ s) :
    NullMeasurableSet {x | f x = g x} μ := by
  let B := ⋃ y ∈ s, f ⁻¹' {y} ∩ g ⁻¹' {y}
  have hB : MeasurableSet B :=
    MeasurableSet.biUnion hs (fun y _ =>
      (hf (MeasurableSet.singleton y)).inter (hg (MeasurableSet.singleton y)))
  apply hB.nullMeasurableSet.congr
  rw [Filter.eventuallyEq_set]
  filter_upwards [hsupp] with x hx
  simp only [B,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
  constructor
  · rintro ⟨y,_,hy,hgy⟩
    exact hy.trans hgy.symm
  · intro he
    exact ⟨f x,hx,rfl,he.symm⟩

end LeanPapers.DirectSums.Risk
