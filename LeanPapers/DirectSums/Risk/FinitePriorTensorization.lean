import LeanPapers.DirectSums.Risk.FinitePriorMeasurable
import Mathlib.MeasureTheory.Constructions.Pi

/-! Proposition A.2 for actual independent input laws and finite priors. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.FinitePrior

variable {Θ Z O Y : Type*} [Fintype Θ] [Nonempty Θ] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- A product trial records the input path and the training observation in
each coordinate. -/
def productPath {A : Type*} (r : ℕ) (f : Z → Θ → A)
    (z : Fin r → Z) (t : Fin r → Θ) (i : Fin r) : A :=
  f (z i) (t i)

private theorem dirac_singleton_product {r : ℕ} (x y : Fin r → Y) :
    (Measure.dirac x).real {y} = ∏ i, (Measure.dirac (x i)).real {y i} := by
  simp only [dirac_real_singleton]
  by_cases h : x = y
  · simp [h]
  · have hn : ∃ i, x i ≠ y i := by
      by_contra! hNot
      exact h (funext hNot)
    obtain ⟨i,hi⟩ := hn
    rw [if_neg h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

omit [MeasurableSpace Z] in
private theorem pointwise_product_accuracy_le {r : ℕ} (π : Law Θ)
    (obs : Z → Θ → O) (label : Z → Θ → Y) (z : Fin r → Z)
    (K : (Fin r → O) → Measure (Fin r → Y)) (hK : ∀ o, IsProbabilityMeasure (K o)) :
    (Law.pi (fun _ : Fin r => π)).expect
        (fun t => (K (productPath r obs z t)).real {productPath r label z t}) ≤
      ∏ i, value π obs label (z i) := by
  let codeO (o : Fin r → O) (i : Fin r) := matchCode (obs (z i)) (o i)
  let codeY (y : Fin r → Y) (i : Fin r) := matchCode (label (z i)) (y i)
  have hObs (s t : Fin r → Θ)
      (h : codeO (productPath r obs z s) = codeO (productPath r obs z t)) :
      productPath r obs z s = productPath r obs z t := funext (fun i =>
    (matchCode_realized_iff (obs (z i)) (s i) (obs (z i) (t i))).mp (congrFun h i))
  have hLabel (t : Fin r → Θ) :
      codeY ⁻¹' {codeY (productPath r label z t)} = {productPath r label z t} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      exact ((matchCode_realized_iff (label (z i)) (t i) (y i)).mp (congrFun h.symm i)).symm
    · intro h
      rw [h]
  have hCode : Measurable codeY :=
    measurable_pi_iff.mpr (fun i => (measurable_matchCode (label (z i))).comp (measurable_pi_apply i))
  have h := pointwise_accuracy_le_bayes_of_codes (Law.pi (fun _ : Fin r => π))
    (productPath r obs z) (productPath r label z) codeO codeY hObs hLabel hCode K hK
  change _ ≤ bayesAccuracy (pointExperiment (fun t i => matrix obs (z i) (t i))
    (fun t i => matrix label (z i) (t i))) (Law.pi (fun _ : Fin r => π)) at h
  rw [pointExperiment_product,bayesAccuracy_product] at h
  exact h

private theorem admissible_product_decision {r : ℕ} (μ : Measure Z) (π : Law Θ)
    {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    Admissible (Measure.pi (fun _ : Fin r => μ)) (productPath r obs) (productPath r label)
      (fun z o => Measure.dirac (fun i => decision π obs label (z i) (o i))) := by
  refine ⟨fun _ _ => inferInstance,fun t => ?_⟩
  simp_rw [dirac_singleton_product]
  apply Measurable.aestronglyMeasurable
  apply Finset.measurable_prod
  intro i _
  exact (measurable_decision_success π hObs hLabel (t i)).comp (measurable_pi_apply i)

/-- Exact optimal average accuracy for the independent product of a finite
prior. Every targetwise admissible randomized law is bounded, and a
deterministic rule attains the equality. -/
theorem finite_prior_tensorization_targetwise (r : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ]
    (π : Law Θ) {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    let nu := Measure.pi (fun _ : Fin r => μ)
    let prior := Law.pi (fun _ : Fin r => π)
    let b := ∫ z, value π obs label z ∂μ
    (∀ K, Admissible nu (productPath r obs) (productPath r label) K →
      averagedAccuracy nu prior (productPath r obs) (productPath r label) K ≤ b^r) ∧
    ∃ D : (Fin r → Z) → (Fin r → O) → (Fin r → Y),
      Admissible nu (productPath r obs) (productPath r label) (fun z o => Measure.dirac (D z o)) ∧
      averagedAccuracy nu prior (productPath r obs) (productPath r label) (fun z o => Measure.dirac (D z o)) = b^r := by
  dsimp only
  constructor
  · intro K hK
    have hFact : (∫ z : Fin r → Z, ∏ i, value π obs label (z i) ∂Measure.pi (fun _ => μ)) =
        (∫ z, value π obs label z ∂μ)^r := by
      simpa only [Fintype.card_fin] using
        (integral_fintype_prod_eq_pow (ι := Fin r) (μ := μ) (value π obs label))
    rw [averagedAccuracy_eq_integral _ hK,← hFact]
    have hInt : Integrable (value π obs label) μ :=
      integrable_unit_bounded (measurable_value π hObs hLabel).aestronglyMeasurable
        (value_nonneg_le_one π obs label)
    exact integral_mono_of_nonneg
      (ae_of_all _ (fun _ => Law.expect_nonneg _ _ (fun _ => measureReal_nonneg)))
      (Integrable.fintype_prod (fun _ => hInt))
      (ae_of_all _ (fun z => pointwise_product_accuracy_le π obs label z (K z) (hK.1 z)))
  · refine ⟨fun z o i => decision π obs label (z i) (o i),
      admissible_product_decision μ π hObs hLabel,?_⟩
    rw [averagedAccuracy_eq_integral _ (admissible_product_decision μ π hObs hLabel)]
    have hEq (z : Fin r → Z) :
        (Law.pi (fun _ : Fin r => π)).expect (fun t : Fin r → Θ =>
          (Measure.dirac (fun i => decision π obs label (z i) (obs (z i) (t i)))).real
            {fun i => label (z i) (t i)}) =
        ∏ i, π.expect (fun t => (Measure.dirac (decision π obs label (z i) (obs (z i) t))).real
            {label (z i) t}) := by
      simp_rw [dirac_singleton_product]
      exact Law.expect_pi (fun _ : Fin r => π)
        (fun i t => (Measure.dirac (decision π obs label (z i) (obs (z i) t))).real {label (z i) t})
    change (∫ z, (Law.pi (fun _ : Fin r => π)).expect (fun t : Fin r → Θ =>
      (Measure.dirac (fun i => decision π obs label (z i) (obs (z i) (t i)))).real
        {fun i => label (z i) (t i)}) ∂Measure.pi (fun _ => μ)) = _
    simp_rw [hEq]
    let g (z : Z) := π.expect (fun t => (Measure.dirac (decision π obs label z (obs z t))).real {label z t})
    change (∫ z : Fin r → Z, ∏ i, g (z i) ∂Measure.pi (fun _ => μ)) = _
    rw [integral_fintype_prod_eq_pow (μ := μ) g,Fintype.card_fin]
    change (∫ z, π.expect (fun t =>
      (Measure.dirac (decision π obs label z (obs z t))).real {label z t}) ∂μ)^r = _
    rw [← averagedAccuracy_eq_integral π (decision_admissible μ π hObs hLabel)]
    exact congrArg (fun y : ℝ => y^r) (finite_prior_measured_accuracy_attained π hObs hLabel).2

end LeanPapers.DirectSums.Risk.FinitePrior
