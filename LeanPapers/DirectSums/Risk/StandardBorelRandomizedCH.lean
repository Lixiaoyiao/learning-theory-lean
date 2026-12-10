import LeanPapers.DirectSums.BorelFunctionCardinality
import LeanPapers.DirectSums.Risk.FinitePriorIID
import LeanPapers.DirectSums.Risk.PrefixTargetwiseMinimax
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! The randomized CH implication of Theorem A.4 for uncountable labels. -/

open Set MeasureTheory
open scoped Cardinal

noncomputable section

namespace LeanPapers.DirectSums.Risk

theorem exists_singleton_free_probability_of_standardBorel (Y : Type*)
    [MeasurableSpace Y] [StandardBorelSpace Y] (hY : ¬ Countable Y) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ∀ y, ν {y} = 0 := by
  letI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
    norm_num
  have hR : ¬ Countable ℝ := fun h => Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)
  let e : ℝ ≃ᵐ Y := PolishSpace.measurableEquivOfNotCountable hR hY
  refine ⟨Measure.map e ((volume : Measure ℝ).restrict (Icc 0 1)),
    Measure.isProbabilityMeasure_map e.measurable.aemeasurable,fun y => ?_⟩
  rw [MeasurableEquiv.map_apply]
  have hPre : e ⁻¹' {y} = {e.symm y} := by
    ext x
    change e x = y ↔ x = e.symm y
    exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply y).symm),
      fun h => (congrArg e h).trans (e.apply_symm_apply y)⟩
  rw [hPre]
  exact measure_singleton _

universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

abbrev BorelConcept (H : Set {h : X → Y // Measurable h}) := {h // h ∈ H}

omit [StandardBorelSpace X] in
theorem measurableSet_borelConcept_eq {H : Set {h : X → Y // Measurable h}}
    (f g : BorelConcept H) : MeasurableSet {x | f.val.val x = g.val.val x} := by
  let b := measurableEmbedding_embeddingReal Y
  simpa only [Function.comp_apply,b.injective.eq_iff] using measurableSet_eq_fun
    (b.measurable.comp f.val.property) (b.measurable.comp g.val.property)

/-- Transfer the CH order on Borel functions to any subclass. -/
theorem borelConcept_with_countable_prefix_of_CH {H : Set {h : X → Y // Measurable h}}
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) {P : Prop}
    (use : ∀ [LinearOrder (BorelConcept H)] [WellFoundedLT (BorelConcept H)],
      (∀ f : BorelConcept H, Countable (Iic f)) → P) : P := by
  obtain ⟨index,hCount⟩ := standardBorelFunction_countable_prefix_index_of_CH X Y hCH
  let e (f : BorelConcept H) := index f.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext (index.injective h)
  letI : LinearOrder (BorelConcept H) := LinearOrder.lift' e he
  letI : WellFoundedLT (BorelConcept H) := ⟨InvImage.wf e wellFounded_lt⟩
  have hPref (f : BorelConcept H) : Countable (Iic f) := by
    have hLt : (Iio f).Countable := by
      letI := hCount f.val
      exact (show Function.Injective (fun g : Iio f =>
        (⟨g.val.val,g.property⟩ : {g // index g < index f.val})) from
        fun _ _ h => Subtype.ext (Subtype.ext
          (congrArg (fun k : {g // index g < index f.val} => k.val) h))).countable
    rw [← Iio_union_right]
    exact hLt.union (countable_singleton f)
  exact use hPref

/-- For an arbitrary nonempty class of Borel concepts, CH supplies countable
initial segments, and the finite-prior identity holds in the uncountable-label
targetwise model for actual iid paths. -/
theorem iid_targetwiseMinimax_of_CH_uncountable_labels
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) (hY : ¬ Countable Y)
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let h (f : BorelConcept H) := f.val.val
    FinitePrior.targetwiseMinimaxAccuracy μ (FinitePrior.trainingPath h) (FinitePrior.testPath h) =
      sInf (FinitePrior.finitePriorValues μ (FinitePrior.trainingPath h) (FinitePrior.testPath h)) := by
  refine borelConcept_with_countable_prefix_of_CH (H := H) hCH (fun hPref => ?_)
  obtain ⟨ν,hν,hFree⟩ := exists_singleton_free_probability_of_standardBorel Y hY
  letI := hν
  let h (f : BorelConcept H) := f.val.val
  obtain ⟨hT,hL⟩ := FinitePrior.iid_measurable_agreement (n := n) h measurableSet_borelConcept_eq
  exact targetwiseMinimaxAccuracy_eq_finitePriors_of_countable_prefix
    (Measure.pi (fun _ : Fin (n+1) => D)) ν hFree _ _ hT hL hPref

/-- Exact randomized direct-sum risk under CH in the uncountable-label case. -/
theorem iid_targetwiseMinimaxRisk_power_of_CH_uncountable_labels
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) (hY : ¬ Countable Y)
    (D : Measure X) [IsProbabilityMeasure D] (n r : ℕ) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let h (f : BorelConcept H) := f.val.val
    let train := FinitePrior.trainingPath h (n := n)
    let label := FinitePrior.testPath h (n := n)
    FinitePrior.targetwiseMinimaxRisk (Measure.pi (fun _ : Fin r => μ))
      (FinitePrior.productPath r train) (FinitePrior.productPath r label) =
        1-(1-FinitePrior.targetwiseMinimaxRisk μ train label)^r := by
  let h (f : BorelConcept H) := f.val.val
  obtain ⟨hT,hL⟩ := FinitePrior.iid_measurable_agreement (n := n) h measurableSet_borelConcept_eq
  exact FinitePrior.targetwiseMinimaxRisk_power_of_finite_prior_identity r
    (Measure.pi (fun _ : Fin (n+1) => D)) hT hL
    (iid_targetwiseMinimax_of_CH_uncountable_labels hCH hY D n (H := H))

end LeanPapers.DirectSums.Risk
