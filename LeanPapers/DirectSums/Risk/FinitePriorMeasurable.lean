import LeanPapers.DirectSums.Risk.FinitePriorPointwise

/-! Finite-prior Bayes accuracy for targetwise measurable prediction. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.FinitePrior

variable {Θ Z O Y : Type*} [Fintype Θ] [Nonempty Θ] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Pairwise equality of the targets is measurable on the common input path. -/
def MeasurableAgreement {A : Type*} (f : Z → Θ → A) : Prop :=
  ∀ i j, MeasurableSet {z | f z i = f z j}

def matrix {A : Type*} (f : Z → Θ → A) (z : Z) (i : Θ) : Θ → Bool :=
  matchCode (f z) (f z i)

omit [Fintype Θ] [Nonempty Θ] in
theorem measurable_matrix {A : Type*} {f : Z → Θ → A} (h : MeasurableAgreement f) :
    Measurable (matrix f) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  change Measurable (fun z => decide (f z j = f z i))
  exact (Measurable.ite (h j i) measurable_const measurable_const :
    Measurable (fun z => if f z j = f z i then true else false))

def experiment (obs : Z → Θ → O) (label : Z → Θ → Y) (z : Z) :
    Experiment Θ (Θ → Bool) (Θ → Bool) :=
  pointExperiment (matrix obs z) (matrix label z)

def value (π : Law Θ) (obs : Z → Θ → O) (label : Z → Θ → Y) (z : Z) : ℝ :=
  bayesAccuracy (experiment obs label z) π

omit [Nonempty Θ] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem measurable_value (π : Law Θ) {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    Measurable (value π obs label) := by
  let out (M : (Θ → Θ → Bool) × (Θ → Θ → Bool)) : ℝ :=
    bayesAccuracy (pointExperiment M.1 M.2) π
  have hO : Measurable (matrix obs) := measurable_matrix hObs
  have hL : Measurable (matrix label) := measurable_matrix hLabel
  have hOut : Measurable out := measurable_of_finite out
  change Measurable (out ∘ (fun z => (matrix obs z,matrix label z)))
  exact hOut.comp (hO.prodMk hL)

/-- Probability laws may depend arbitrarily on inputs and observed labels.
Only success on each fixed target path must be measurable up to null sets. -/
def Admissible (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y)
    (K : Z → O → Measure Y) : Prop :=
  (∀ z o, IsProbabilityMeasure (K z o)) ∧
    ∀ i, AEStronglyMeasurable (fun z => (K z (obs z i)).real {label z i}) μ

def averagedAccuracy (μ : Measure Z) (π : Law Θ) (obs : Z → Θ → O) (label : Z → Θ → Y)
    (K : Z → O → Measure Y) : ℝ :=
  π.expect (fun i => ∫ z, (K z (obs z i)).real {label z i} ∂μ)

theorem integrable_unit_bounded {μ : Measure Z} [IsFiniteMeasure μ] {f : Z → ℝ}
    (hm : AEStronglyMeasurable f μ) (hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : Integrable f μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono' hm (ae_of_all μ (fun z => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hb z).1] using (hb z).2))

omit [Nonempty Θ] [MeasurableSingletonClass Y] in
theorem averagedAccuracy_eq_integral {μ : Measure Z} [IsFiniteMeasure μ] (π : Law Θ)
    {obs : Z → Θ → O} {label : Z → Θ → Y} {K : Z → O → Measure Y}
    (hK : Admissible μ obs label K) :
    averagedAccuracy μ π obs label K =
      ∫ z, π.expect (fun i => (K z (obs z i)).real {label z i}) ∂μ := by
  unfold averagedAccuracy Law.expect
  have hInt (i : Θ) : Integrable (fun z => (K z (obs z i)).real {label z i}) μ := by
    apply integrable_unit_bounded (hK.2 i)
    intro z
    letI := hK.1 z (obs z i)
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  rw [integral_finset_sum Finset.univ (fun i _ => (hInt i).const_mul (π.mass i))]
  simp only [integral_const_mul]

omit [Nonempty Θ] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem value_nonneg_le_one (π : Law Θ) (obs : Z → Θ → O) (label : Z → Θ → Y) (z : Z) :
    0 ≤ value π obs label z ∧ value π obs label z ≤ 1 :=
  ⟨bayesAccuracy_nonneg _ _,bayesAccuracy_le_one _ _⟩

theorem averagedAccuracy_le_integral_value {μ : Measure Z} [IsFiniteMeasure μ] (π : Law Θ)
    {obs : Z → Θ → O} {label : Z → Θ → Y} {K : Z → O → Measure Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label)
    (hK : Admissible μ obs label K) :
    averagedAccuracy μ π obs label K ≤ ∫ z, value π obs label z ∂μ := by
  rw [averagedAccuracy_eq_integral π hK]
  apply integral_mono_of_nonneg (ae_of_all μ (fun z => π.expect_nonneg _ (fun _ => measureReal_nonneg)))
    (integrable_unit_bounded (measurable_value π hObs hLabel).aestronglyMeasurable
      (value_nonneg_le_one π obs label))
  apply ae_of_all
  intro z
  exact pointwise_accuracy_le_bayes_of_codes π (obs z) (label z)
    (matchCode (obs z)) (matchCode (label z))
    (fun i j h => (matchCode_realized_iff (obs z) i (obs z j)).mp h)
    (matchCode_fiber (label z)) (measurable_matchCode (label z)) (K z) (hK.1 z)

def decision (π : Law Θ) (obs : Z → Θ → O) (label : Z → Θ → Y) (z : Z) (o : O) : Y :=
  label z (representative (matrix label z)
    (bayesLabel (experiment obs label z) π (matchCode (obs z) o)))

theorem dirac_real_singleton (a b : Y) :
    (Measure.dirac a).real {b} = if a = b then 1 else 0 := by
  rw [measureReal_def,Measure.dirac_apply]
  by_cases h : a = b <;> simp [h]

theorem measurable_decision_success (π : Law Θ) {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) (i : Θ) :
    Measurable (fun z => (Measure.dirac (decision π obs label z (obs z i))).real {label z i}) := by
  let success (M : (Θ → Θ → Bool) × (Θ → Θ → Bool)) : ℝ :=
    if M.2 i (representative M.2 (bayesLabel (pointExperiment M.1 M.2) π (M.1 i)) ) then 1 else 0
  have he : (fun z => (Measure.dirac (decision π obs label z (obs z i))).real {label z i}) =
      success ∘ (fun z => (matrix obs z,matrix label z)) := by
    funext z
    rw [dirac_real_singleton]
    let j := representative (matrix label z)
      (bayesLabel (experiment obs label z) π (matrix obs z i))
    change (if label z j = label z i then (1 : ℝ) else 0) =
      if matchCode (label z) (label z i) j then 1 else 0
    simp [matchCode]
  rw [he]
  exact (measurable_of_countable success).comp
    ((measurable_matrix hObs).prodMk (measurable_matrix hLabel))

theorem decision_admissible (μ : Measure Z) (π : Law Θ) {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    Admissible μ obs label (fun z o => Measure.dirac (decision π obs label z o)) :=
  ⟨fun _ _ => inferInstance,fun i => (measurable_decision_success π hObs hLabel i).aestronglyMeasurable⟩

omit [MeasurableSpace Z] in
theorem pointwise_value_le_decision (π : Law Θ)
    (obs : Z → Θ → O) (label : Z → Θ → Y) (z : Z) :
    value π obs label z ≤
      π.expect (fun i => (Measure.dirac (decision π obs label z (obs z i))).real {label z i}) := by
  unfold value
  rw [← average_accuracy_bayes_rule]
  apply Law.expect_mono
  intro i
  let c := bayesLabel (experiment obs label z) π (matrix obs z i)
  change (Law.point (matrix obs z i,matrix label z i)).expect
    (fun oc => (Law.point (bayesLabel (experiment obs label z) π oc.1)).mass oc.2) ≤ _
  rw [Law.expect_point,dirac_real_singleton]
  change (Law.point c).mass (matrix label z i) ≤
    if decision π obs label z (obs z i) = label z i then 1 else 0
  by_cases h : matrix label z i = c
  · have hc := representative_spec (matrix label z) c ⟨i,h⟩
    have he : decision π obs label z (obs z i) = label z i :=
      (matchCode_realized_iff (label z) _ (label z i)).mp (hc.trans h.symm)
    simp [Law.point,h,he]
  · simp only [Law.point,h,if_false]
    split <;> norm_num

/-- The exact finite-prior measurable Bayes optimum, attained by a rule with
measurable target success even when the observation and its label space are arbitrary. -/
theorem finite_prior_measured_accuracy_attained {μ : Measure Z} [IsFiniteMeasure μ] (π : Law Θ)
    {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    Admissible μ obs label (fun z o => Measure.dirac (decision π obs label z o)) ∧
      averagedAccuracy μ π obs label (fun z o => Measure.dirac (decision π obs label z o)) =
        ∫ z, value π obs label z ∂μ := by
  have hK := decision_admissible μ π hObs hLabel
  refine ⟨hK,le_antisymm (averagedAccuracy_le_integral_value π hObs hLabel hK) ?_⟩
  rw [averagedAccuracy_eq_integral π hK]
  have hInt : Integrable (fun z =>
      π.expect (fun i => (Measure.dirac (decision π obs label z (obs z i))).real {label z i})) μ := by
    apply integrable_unit_bounded
    · unfold Law.expect
      exact (Finset.measurable_sum Finset.univ (fun i _ =>
        (measurable_decision_success π hObs hLabel i).const_mul _)).aestronglyMeasurable
    · intro z
      exact ⟨π.expect_nonneg _ (fun _ => measureReal_nonneg),π.expect_le_one _ (fun _ => measureReal_le_one)⟩
  exact integral_mono_of_nonneg (ae_of_all μ (fun z => (value_nonneg_le_one π obs label z).1))
    hInt (ae_of_all μ (pointwise_value_le_decision π obs label))

end LeanPapers.DirectSums.Risk.FinitePrior
