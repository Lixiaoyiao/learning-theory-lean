import LeanPapers.DirectSums.Risk.MeasuredDyadicMenuAssembly
import LeanPapers.DirectSums.Risk.QuantitativeSetupMenuLearner

/-! The actual measurable agnostic learner built from all the stages of Appendix B. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- The full scheduled learner with explicit measurability of the finite
comparison traces and realizable candidate rule. All data blocks are iid. -/
theorem exists_measurable_dyadic_agnosticLearner_of_measurableChoices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableEq Y] [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (hTrace : HasMeasurableFiniteMenuTrace H)
    {d v n : ℕ} (hd : 0 < d) (hRealizable : HasMeasurableRealizableLearnerBound H d (menuCandidateSize (2*d)))
    (hN : natarajanAtMost H v)
    (hv : 0 < v) (hvn : v < n+1) (J k : ℕ) :
    ∃ A : Learner X Y ((k+1)+(menuScheduleSize (2*d) J+n)),
      Measurable (fun sx : LabeledSample X Y ((k+1)+(menuScheduleSize (2*d) J+n)) × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        (poolGameRegretConstant + dyadicInverseMomentConstant 5)*Real.sqrt ((v:ℝ)/((n:ℝ)+1)) +
          5*(1/2:ℝ)^J + 2/((k:ℝ)+1) := by
  rw [← dyadicDataSize_eq_menuScheduleSize d J]
  obtain ⟨B,hB,hStage⟩ := exists_measured_dyadic_menuStage_of_realizableLearner hMeas hd hRealizable
  let y := Classical.choice ‹Nonempty Y›
  obtain ⟨A,hA,hBound⟩ := exists_quantitative_deterministic_setupMenuLearner_of_measurableTrace hH hMeas hTrace hN hv hvn k
    (dyadicMenuSeed d J) none y (dyadicMenuLabels B y) (dyadicMenuLaw B y)
    (measurable_dyadicMenuLabels B y hB) (measurable_dyadicMenuLaw_mass B y hB)
    (dyadicMenuLaw_default_pos B y) (fun _ _ => rfl) (dyadicMenuLaw_injOn B y)
  refine ⟨A,hA,fun μ hμ => hBound μ hμ _ _ ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  intro f hf
  apply dyadicMenuSetup_moment_bounds B y hB μ f (hMeas f hf) 5 (by norm_num)
  intro s hs
  rw [measuredDyadicPrefixRisk_prod_eq B hB μ f (hMeas f hf) s hs]
  exact measuredDyadicPrefixRisk_decay B hB μ f (hMeas f hf) (fun j => hStage j μ hμ f hf) s hs

/-- A countable pointwise loss core discharges both measurable choices. -/
theorem exists_measurable_dyadic_agnosticLearner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableEq Y] [Nonempty Y]
    {H : Set (X → Y)} (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {d v n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v)
    (hv : 0 < v) (hvn : v < n+1) (J k : ℕ) :
    ∃ A : Learner X Y ((k+1)+(menuScheduleSize (2*d) J+n)),
      Measurable (fun sx : LabeledSample X Y ((k+1)+(menuScheduleSize (2*d) J+n)) × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X×Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        (poolGameRegretConstant + dyadicInverseMomentConstant 5)*Real.sqrt ((v:ℝ)/((n:ℝ)+1)) +
          5*(1/2:ℝ)^J + 2/((k:ℝ)+1) :=
  exists_measurable_dyadic_agnosticLearner_of_measurableChoices hH hMeas
    (hCore.hasMeasurableFiniteMenuTrace hMeas) hd
    (exists_measurable_realizableLearner_le_twice_ds_div_succ hH hMeas hCore hD _) hN hv hvn J k

end LeanPapers.DirectSums.Risk
