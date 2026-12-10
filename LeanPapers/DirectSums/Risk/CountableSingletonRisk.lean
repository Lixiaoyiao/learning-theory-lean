import LeanPapers.DirectSums.Risk.CountableLogFreeLower

/-! The singleton boundary case for the measured agnostic risk. -/

open MeasureTheory

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- The constant rule returning the sole concept has exactly zero minimax excess. -/
theorem measuredAgnosticRisk_measurable_singleton_eq_zero {X Y : Type*} [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableEq Y] (f : X → Y) (hfM : Measurable f) (n : ℕ) : measuredAgnosticRisk {f} n = 0 := by
  let K := {r : ℝ | ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
    ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess {f} μ A ≤ r}
  have hnonneg : ∀ r ∈ K, 0 ≤ r := by
    rintro r ⟨A, _, hA⟩
    let x := Classical.choice ‹Nonempty X›
    let μ : Measure (X × Y) := Measure.dirac (x, f x)
    have h := hA μ inferInstance
    have hf : (∫ z : X × Y, error (f z.1) z.2 ∂μ) = 0 := by
      simp [μ, integral_dirac, error]
    rw [measuredAgnosticExcess, Set.image_singleton, csInf_singleton, hf, sub_zero] at h
    exact (integral_nonneg (fun s => error_nonneg (A (Fin.tail s) (s 0).1) (s 0).2)).trans h
  have hz : (0 : ℝ) ∈ K := by
    refine ⟨fun _ => f, hfM.comp measurable_snd, fun μ hμ => ?_⟩
    letI : IsProbabilityMeasure μ := hμ
    let loss (z : X × Y) := error (f z.1) z.2
    rw [measuredAgnosticExcess, Set.image_singleton, csInf_singleton]
    change (∫ s : Fin (n+1) → X × Y, loss (s 0) ∂Measure.pi (fun _ => μ)) - (∫ z, loss z ∂μ) ≤ 0
    have hL : Measurable loss := Measurable.ite (measurableSet_eq_fun (hfM.comp measurable_fst) measurable_snd)
      measurable_const measurable_const
    have hmeas : AEStronglyMeasurable loss μ := hL.aestronglyMeasurable
    rw [integral_comp_eval (i := (0 : Fin (n+1))) hmeas, sub_self]
  change sInf K = 0
  exact le_antisymm (csInf_le ⟨0,hnonneg⟩ hz) (le_csInf ⟨0,hz⟩ hnonneg)

theorem measuredAgnosticRisk_singleton_eq_zero {X Y : Type*} [Nonempty X] [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : X → Y) (n : ℕ) : measuredAgnosticRisk {f} n = 0 :=
  measuredAgnosticRisk_measurable_singleton_eq_zero f (measurable_of_countable f) n

end LeanPapers.DirectSums.Risk
