import LeanPapers.DirectSums.Risk.MeasuredDyadicAgnosticLearner
import LeanPapers.DirectSums.Risk.MeasuredScheduleBudget
import LeanPapers.DirectSums.Risk.CountableDomainLossCore
import LeanPapers.DirectSums.Risk.CountableSingletonRisk

/-! Both sides of the agnostic envelope for measurable multiclass learning. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableEq Y]

/-- Theorem 3.2 with explicit measurable ordered-pool one-inclusion and
finite comparison traces. The remaining choices in the construction are
measurable for arbitrary standard Borel inputs and labels. -/
theorem measuredAgnosticRisk_logFree_two_sided_of_measurableChoices
    {H : Set (X → Y)} (hMeas : ∀ f ∈ H, Measurable f) (hTrace : HasMeasurableFiniteMenuTrace H)
    {d v N : ℕ} (hD : DS.Exact H 1 d) (hNar : HasNatarajanDim H v)
    (hOne : HasMeasurableOrderedOneInclusion H d (menuCandidateSize (2*d)))
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hn : 0 < N) :
    (1/64:ℝ)*agnosticEnvelope (N:ℝ) (d:ℝ) (v:ℝ) ≤ measuredAgnosticRisk H N ∧
      measuredAgnosticRisk H N ≤ measuredAgnosticUpperConstant*agnosticEnvelope (N:ℝ) (d:ℝ) (v:ℝ) := by
  have hx : ∃ x, f x ≠ g x := by by_contra! hh; exact hne (funext hh)
  letI : Nonempty Y := ⟨f hx.choose⟩
  obtain ⟨hDS,x,hN⟩ := singlePoint_witnesses_of_ne hf hg hne
  have hd : 0 < d := hD.2 1 hDS
  have hv : 0 < v := hNar.2 1 x hN
  exact measuredAgnosticRisk_logFree_two_sided_of_schedule hMeas hd hv hn hD hNar hf hg hne
    (fun _ hvn J reserve => exists_measurable_dyadic_agnosticLearner_of_measurableChoices ⟨f,hf⟩ hMeas
      hTrace hd (exists_measurable_realizableLearner_of_ordered_oneInclusion hMeas hOne) hNar.2 hv hvn J reserve)

/-- One deterministic jointly measurable learner attains the log-free upper
bound for every iid distribution. X, Y and H may be uncountable. -/
theorem exists_measurable_logFree_multiclass_agnosticUpper [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {d v N : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (hv : 0 < v) (hNar : natarajanAtMost H v) (hn : 0 < N) :
    ∃ A : Learner X Y N, Measurable (fun sx : LabeledSample X Y N × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        measuredAgnosticUpperConstant * agnosticEnvelope (N:ℝ) (d:ℝ) (v:ℝ) :=
  exists_measurable_logFree_agnosticUpper_of_schedule hH hMeas hd hv hn
    (fun _ hvn J reserve => exists_measurable_dyadic_agnosticLearner hH hMeas hCore hd hD hNar hv hvn J reserve)

/-- Theorem 3.2 for standard Borel multiclass problems with a countable loss
core. The same two dimension terms are necessary and sufficient at every
positive sample size. -/
theorem measuredAgnosticRisk_logFree_two_sided_multiclassCore
    {H : Set (X → Y)} (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {d v N : ℕ} (hD : DS.Exact H 1 d) (hNar : HasNatarajanDim H v)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hn : 0 < N) :
    (1/64:ℝ)*agnosticEnvelope (N:ℝ) (d:ℝ) (v:ℝ) ≤ measuredAgnosticRisk H N ∧
      measuredAgnosticRisk H N ≤ measuredAgnosticUpperConstant*agnosticEnvelope (N:ℝ) (d:ℝ) (v:ℝ) := by
  have hx : ∃ x, f x ≠ g x := by by_contra! hh; exact hne (funext hh)
  letI : Nonempty Y := ⟨f hx.choose⟩
  exact measuredAgnosticRisk_logFree_two_sided_of_measurableChoices hMeas
    (hCore.hasMeasurableFiniteMenuTrace hMeas) hD hNar
    (exists_measurable_ordered_oneInclusion ⟨f,hf⟩ hMeas hCore hD.2) hf hg hne hn

/-- On countable standard Borel inputs and labels, the measurable choices
are automatic even when the class itself is uncountable. -/
theorem measuredAgnosticRisk_logFree_two_sided_countableMulticlass [Countable X] [Countable Y]
    {H : Set (X → Y)} {d v N : ℕ} (hD : DS.Exact H 1 d) (hNar : HasNatarajanDim H v)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hn : 0 < N) :
    (1/64:ℝ)*agnosticEnvelope (N:ℝ) (d:ℝ) (v:ℝ) ≤ measuredAgnosticRisk H N ∧
      measuredAgnosticRisk H N ≤ measuredAgnosticUpperConstant*agnosticEnvelope (N:ℝ) (d:ℝ) (v:ℝ) :=
  measuredAgnosticRisk_logFree_two_sided_multiclassCore (fun f _ => measurable_of_countable f)
    (hasCountableLossCore_of_countable H) hD hNar hf hg hne hn

omit [StandardBorelSpace Y] in
/-- A nonempty measurable class with either dimension zero has zero excess. -/
theorem measuredAgnosticRisk_eq_zero_of_multiclass_dimension_zero [Nonempty X]
    {H : Set (X → Y)} (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f)
    (hz : DS.AtMost H 1 0 ∨ natarajanAtMost H 0) (n : ℕ) : measuredAgnosticRisk H n = 0 := by
  obtain ⟨f,hf⟩ := hH
  have hs : H = {f} := by
    ext g
    refine ⟨fun hg => Set.mem_singleton_iff.mpr ?_, fun hg => (Set.mem_singleton_iff.mp hg).symm ▸ hf⟩
    by_contra hne
    obtain ⟨hDS,x,hN⟩ := singlePoint_witnesses_of_ne hg hf hne
    rcases hz with hD | hV
    · exact Nat.not_succ_le_zero _ (hD 1 hDS)
    · exact Nat.not_succ_le_zero _ (hV 1 x hN)
  rw [hs,measuredAgnosticRisk_measurable_singleton_eq_zero f (hMeas f hf)]

end LeanPapers.DirectSums.Risk
