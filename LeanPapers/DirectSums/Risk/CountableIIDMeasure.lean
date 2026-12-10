import LeanPapers.DirectSums.Risk.AtomicLogFreeUpper
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Pi

/-! Interpret the atomic iid upper bound in the standard countable discrete PAC model. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem bounded_countable_integrable {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Countable Z] (μ : Measure Z) [IsFiniteMeasure μ] (f : Z → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable
    (ae_of_all μ (fun a => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf a).1] using (hf a).2))

theorem atomicExpect_eq_integral {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Countable Z] (p : PMF Z) (f : Z → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    atomicExpect p f = ∫ a, f a ∂p.toMeasure := by
  symm
  exact p.integral_eq_tsum f (bounded_countable_integrable p.toMeasure f hf)

/-- Iterated atomic sampling is integration against the ordinary iid product measure. -/
theorem atomicIIDExpect_eq_integral_pi {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Countable Z] (p : PMF Z) (n : ℕ) (f : (Fin n → Z) → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    atomicIIDExpect p n f = ∫ a, f a ∂Measure.pi (fun _ : Fin n => p.toMeasure) := by
  induction n with
  | zero =>
    have he : f = fun _ => f Fin.elim0 := funext (fun s => congrArg f (funext (fun i => i.elim0)))
    rw [he, atomicIIDExpect, integral_const]
    simp
  | succ n ih =>
    let μ := p.toMeasure
    let g (z : Z × (Fin n → Z)) := f (Fin.cons z.1 z.2)
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero']
    change atomicExpect p (fun a => atomicIIDExpect p n (fun s => f (Fin.cons a s))) =
      ∫ z, g z ∂(μ.prod (Measure.pi (fun _ : Fin n => μ)))
    rw [integral_prod g (bounded_countable_integrable _ g (fun a => hf (Fin.cons a.1 a.2)))]
    have he : (fun a => atomicIIDExpect p n (fun s => f (Fin.cons a s))) =
        (fun a => ∫ s, g (a,s) ∂Measure.pi (fun _ : Fin n => μ)) :=
      funext (fun a => ih _ (fun s => hf (Fin.cons a s)))
    rw [← he]
    exact atomicExpect_eq_integral p _ (fun a => atomicIIDExpect_bounds p n _ (fun s => hf (Fin.cons a s)))

/-- Actual iid-measure excess risk, with the first draw held out for testing. -/
def measuredAgnosticExcess {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (H : Set (X → Y)) (μ : Measure (X × Y)) (A : Learner X Y n) : ℝ :=
  (∫ s : Fin (n+1) → X × Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ)) -
    sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H)

/-- For arbitrary probability measures on countable discrete spaces, one jointly
measurable deterministic rule has the same log-free expected excess bound. -/
theorem exists_deterministic_countableMeasure_agnosticUpper {X Y : Type*}
    [Countable X] [Countable Y] [Nonempty Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {H : Set (X → Y)} (hH : H.Nonempty) {d v n : ℕ}
    (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v) (hv : 0 < v) (hn : 0 < n) :
    ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        finiteAgnosticUpperConstant * agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  obtain ⟨A,hmeas,hA⟩ := exists_measurable_countable_agnosticUpper hH hd hD hN hv hn
  refine ⟨A,hmeas,fun μ hμ => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  let p := μ.toPMF
  have hp : p.toMeasure = μ := μ.toPMF_toMeasure
  have hPop (h : X → Y) : atomicPopulationLoss p h = ∫ z, error (h z.1) z.2 ∂μ := by
    unfold atomicPopulationLoss
    rw [atomicExpect_eq_integral p _ (fun z => ⟨error_nonneg _ _, error_le_one _ _⟩), hp]
  have hExp : atomicExpectedLoss p A =
      ∫ s : Fin (n+1) → X × Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ) := by
    unfold atomicExpectedLoss
    rw [atomicIIDExpect_eq_integral_pi p _ _ (fun s => ⟨error_nonneg _ _, error_le_one _ _⟩), hp]
  have h := hA p
  unfold atomicAgnosticExcess at h
  rw [hExp, funext hPop] at h
  exact h

end LeanPapers.DirectSums.Risk
