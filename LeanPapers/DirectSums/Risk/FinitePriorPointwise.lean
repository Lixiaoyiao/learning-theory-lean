import LeanPapers.DirectSums.Risk.Bayes
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Pointwise Bayes grouping for finite target priors and arbitrary output spaces. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace FinitePrior

/-- The finite code of a label against the possible labels of the targets. -/
def matchCode {Θ Y : Type*} (labels : Θ → Y) (y : Y) (i : Θ) : Bool :=
  decide (labels i = y)

theorem matchCode_realized_iff {Θ Y : Type*} (labels : Θ → Y) (i : Θ) (y : Y) :
    matchCode labels (labels i) = matchCode labels y ↔ labels i = y := by
  constructor
  · intro h
    simpa [matchCode] using (congrFun h i).symm
  · intro h
    rw [h]

theorem matchCode_fiber {Θ Y : Type*} (labels : Θ → Y) (i : Θ) :
    matchCode labels ⁻¹' {matchCode labels (labels i)} = {labels i} := by
  ext y
  simp only [Set.mem_preimage,Set.mem_singleton_iff,eq_comm (a := matchCode labels y),
    matchCode_realized_iff,eq_comm (a := y)]

theorem measurable_matchCode {Θ Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (labels : Θ → Y) : Measurable (matchCode labels) := by
  apply measurable_pi_iff.mpr
  intro i
  have he : {x | labels i = x} = ({labels i} : Set Y) := by ext x; exact eq_comm
  have hSet : MeasurableSet {x | labels i = x} := he ▸ MeasurableSet.singleton (labels i)
  change Measurable (fun x => decide (labels i = x))
  exact (Measurable.ite hSet measurable_const measurable_const :
    Measurable (fun x => if labels i = x then true else false))

/-- Choose a target representative of a code, with a fixed fallback elsewhere. -/
def representative {Θ C : Type*} [Nonempty Θ] (code : Θ → C) (c : C) : Θ :=
  if h : ∃ i, code i = c then h.choose else Classical.choice ‹Nonempty Θ›

theorem representative_spec {Θ C : Type*} [Nonempty Θ] (code : Θ → C) (c : C)
    (hc : ∃ i, code i = c) : code (representative code c) = c := by
  unfold representative
  rw [dif_pos hc]
  exact hc.choose_spec

/-- Conditional on the unlabeled input path, each finite target determines
one observation code and test-label code. -/
def pointExperiment {Θ A B : Type*} [Fintype A] [Fintype B]
    (obs : Θ → A) (label : Θ → B) : Experiment Θ A B :=
  fun i => Law.point (obs i,label i)

private def lawOfFiniteMeasure {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] : Law A where
  mass a := μ.real {a}
  mass_nonneg _ := ENNReal.toReal_nonneg
  sum_mass := by
    simpa only [integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one] using
      (integral_fintype (integrable_const (μ := μ) (1 : ℝ))).symm

/-- Finite Bayes accuracy bounds any possibly continuous output law if the
codes distinguish realized observations and each realized label has a singleton fiber. -/
theorem pointwise_accuracy_le_bayes_of_codes {Θ O Y A B : Type*}
    [Fintype Θ] [Nonempty Θ] [Fintype A] [Fintype B] [Nonempty B]
    [MeasurableSpace Y] [MeasurableSpace B] [MeasurableSingletonClass B]
    (π : Law Θ) (obs : Θ → O) (label : Θ → Y) (encodeO : O → A) (encodeY : Y → B)
    (hObs : ∀ i j, encodeO (obs i) = encodeO (obs j) → obs i = obs j)
    (hLabel : ∀ i, encodeY ⁻¹' {encodeY (label i)} = {label i}) (hEnc : Measurable encodeY)
    (K : O → Measure Y) (hK : ∀ o, IsProbabilityMeasure (K o)) :
    π.expect (fun i => (K (obs i)).real {label i}) ≤
      bayesAccuracy (pointExperiment (encodeO ∘ obs) (encodeY ∘ label)) π := by
  let decode (a : A) := obs (representative (encodeO ∘ obs) a)
  have hDecode (i : Θ) : decode (encodeO (obs i)) = obs i :=
    hObs _ i (representative_spec (encodeO ∘ obs) (encodeO (obs i)) ⟨i,rfl⟩)
  let R (a : A) : Law B := by
    letI : IsProbabilityMeasure (K (decode a)) := hK _
    letI : IsProbabilityMeasure ((K (decode a)).map encodeY) :=
      Measure.isProbabilityMeasure_map hEnc.aemeasurable
    exact lawOfFiniteMeasure ((K (decode a)).map encodeY)
  let E := pointExperiment (encodeO ∘ obs) (encodeY ∘ label)
  have he (i : Θ) : accuracy E R i = (K (obs i)).real {label i} := by
    change (Law.point (encodeO (obs i),encodeY (label i))).expect
      (fun ay => (R ay.1).mass ay.2) = _
    rw [Law.expect_point]
    change ((K (decode (encodeO (obs i)))).map encodeY).real {encodeY (label i)} = _
    simp only [hDecode,measureReal_def,Measure.map_apply hEnc (MeasurableSet.singleton _),hLabel]
  change _ ≤ bayesAccuracy E π
  rw [← funext he]
  exact average_accuracy_le_bayes E π R

theorem pointExperiment_product {I : Type*} [Fintype I] [DecidableEq I]
    {Θ A B : I → Type*} [∀ i, Fintype (Θ i)] [∀ i, Fintype (A i)]
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    (obs : ∀ i, Θ i → A i) (label : ∀ i, Θ i → B i) :
    pointExperiment (fun (θ : ∀ i, Θ i) i => obs i (θ i)) (fun θ i => label i (θ i)) =
      productExperiment (fun i => pointExperiment (obs i) (label i)) := by
  funext θ
  ext oy
  by_cases h : oy = (fun i => obs i (θ i),fun i => label i (θ i))
  · subst oy
    simp [pointExperiment,productExperiment,Law.point]
  · have h' : ∃ i, (oy.1 i,oy.2 i) ≠ (obs i (θ i),label i (θ i)) := by
      by_contra! hh
      exact h (Prod.ext (funext fun i => congrArg Prod.fst (hh i))
        (funext fun i => congrArg Prod.snd (hh i)))
    obtain ⟨i,hi⟩ := h'
    simp only [pointExperiment,productExperiment,Law.point,if_neg h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end FinitePrior
end LeanPapers.DirectSums.Risk
