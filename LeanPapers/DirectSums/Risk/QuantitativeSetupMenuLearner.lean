import LeanPapers.DirectSums.Risk.MeasuredSetupMenuRisk

/-! The complete numerical prediction and reserve transfer for a measured
setup menu, with no separate forward-regret hypothesis. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y E A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableSingletonClass E]
    [MeasurableEq Y] [Fintype E] [Nonempty E] [Fintype A] [Nonempty A]

/-- With measurable finite queried loss patterns, the same deterministic
learner works for all iid laws. Its excess is controlled by the two menu
moments, the log-free Natarajan term, and the reserve rounding error. -/
theorem exists_quantitative_deterministic_setupMenuLearner_of_measurableTrace {H : Set (X → Y)}
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (hTrace : HasMeasurableFiniteMenuTrace H)
    {t n v : ℕ} (hN : natarajanAtMost H v) (hv : 0 < v) (hvn : v < n+1)
    (k : ℕ) (seed : Law E) (default : A) (defaultLabel : Y)
    (labels : (LabeledSample X Y t × E) → X → A → Y)
    (menu : (LabeledSample X Y t × E) → X → Law A)
    (hl : ∀ a, Measurable (fun q : (LabeledSample X Y t × E) × X => labels q.1 q.2 a))
    (hp : ∀ a, Measurable (fun q : (LabeledSample X Y t × E) × X => (menu q.1 q.2).mass a))
    (hDefault : ∀ r x, 0 < (menu r x).mass default)
    (hDefaultLabel : ∀ r x, labels r x default = defaultLabel)
    (hInj : ∀ r x, Set.InjOn (labels r x) {a | 0 < (menu r x).mass a}) :
    ∃ A' : Learner X Y ((k+1)+(t+n)),
      Measurable (fun sx : LabeledSample X Y ((k+1)+(t+n)) × X => A' sx.1 sx.2) ∧
      ∀ (μ : Measure (X×Y)), IsProbabilityMeasure μ → ∀ ε κ : ℝ,
        (∀ f ∈ H,
          Integrable (fun q : (LabeledSample X Y t × E) × (X×Y) =>
            slotWeightedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2) ((measuredMenuSetup t μ seed).prod μ) ∧
          (∫ q, slotOmittedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2
            ∂(measuredMenuSetup t μ seed).prod μ) ≤ ε ∧
          (∫ q, slotWeightedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2
            ∂(measuredMenuSetup t μ seed).prod μ) ≤ κ) →
        measuredAgnosticExcess H μ A' ≤
          (poolGameRegretConstant+κ)*Real.sqrt ((v : ℝ)/((n:ℝ)+1)) + ε + 2/((k : ℝ)+1) := by
  let R := LabeledSample X Y t × E
  let Q := R × (Fin (n+1) → X)
  let x (q : Q) := q.2
  let names (q : Q) (i : Fin (n+1)) (a : A) := labels q.1 (q.2 i) a
  let priors (q : Q) (i : Fin (n+1)) := menu q.1 (q.2 i)
  have hx (i : Fin (n+1)) : Measurable (fun q => x q i) := (measurable_pi_apply i).comp measurable_snd
  have hNames (i : Fin (n+1)) (a : A) : Measurable (fun q => names q i a) :=
    (hl a).comp (measurable_fst.prodMk (hx i))
  have hPriors (i : Fin (n+1)) (a : A) : Measurable (fun q => (priors q i).mass a) :=
    (hp a).comp (measurable_fst.prodMk (hx i))
  obtain ⟨rule,hRule,hCausal,hPath⟩ := exists_measurable_quantitativeMenuForward_of_measurableMenuValue
    hH (hTrace.hasMeasurableFiniteMenuValue hH) hN hv hvn
    default defaultLabel x names priors hx hNames hPriors (fun q i => hDefault q.1 (q.2 i))
    (fun q i => hDefaultLabel q.1 (q.2 i)) (fun q i => hInj q.1 (q.2 i))
  let P (r : R) (x : Fin (n+1) → X) (y : Fin (n+1) → Y) := rule (r,x) y
  have hP (i : Fin (n+1)) (a : A) : Measurable (fun q : R × ((Fin (n+1) → X) × (Fin (n+1) → Y)) =>
      (P q.1 q.2.1 q.2.2 i).mass a) := (hRule i a).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  let m := (n : ℝ)+1
  let γ := Real.sqrt ((v : ℝ)/m)
  let ρ := Real.sqrt ((v : ℝ)*m)*poolGameRegretConstant
  obtain ⟨A',hA',hBound⟩ := exists_measurable_deterministic_independentMenu_bound hH hMeas k seed defaultLabel
    γ ρ (Real.sqrt_nonneg _) P labels menu hP hl hp hInj (fun r x => hCausal (r,x))
    (fun r f hf z => by simpa only [Nat.cast_succ] using hPath (r,Prod.fst ∘ z) (Prod.snd ∘ z) f hf)
  refine ⟨A',hA',fun μ hμ ε κ hCov => (hBound μ hμ ε κ hCov).trans_eq ?_⟩
  have hm : 0 < m := by unfold m; positivity
  have hRoot : γ*m = Real.sqrt ((v : ℝ)*m) := by
    calc
      _ = γ*Real.sqrt (m^2) := by rw [Real.sqrt_sq hm.le]
      _ = _ := by
        unfold γ
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
  have hρ : ρ/m = γ*poolGameRegretConstant := by
    apply (div_eq_iff hm.ne').mpr
    rw [mul_right_comm,hRoot]
  change ρ/m + ε + γ*κ + 2/((k : ℝ)+1) = _
  rw [hρ]
  change γ*poolGameRegretConstant + ε + γ*κ + 2/((k : ℝ)+1) =
    (poolGameRegretConstant+κ)*γ + ε + 2/((k : ℝ)+1)
  ring

/-- A countable pointwise loss core supplies the finite queried trace
measurability for the deterministic iid setup-menu learner. -/
theorem exists_quantitative_deterministic_setupMenuLearner {H : Set (X → Y)}
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {t n v : ℕ} (hN : natarajanAtMost H v) (hv : 0 < v) (hvn : v < n+1)
    (k : ℕ) (seed : Law E) (default : A) (defaultLabel : Y)
    (labels : (LabeledSample X Y t × E) → X → A → Y)
    (menu : (LabeledSample X Y t × E) → X → Law A)
    (hl : ∀ a, Measurable (fun q : (LabeledSample X Y t × E) × X => labels q.1 q.2 a))
    (hp : ∀ a, Measurable (fun q : (LabeledSample X Y t × E) × X => (menu q.1 q.2).mass a))
    (hDefault : ∀ r x, 0 < (menu r x).mass default)
    (hDefaultLabel : ∀ r x, labels r x default = defaultLabel)
    (hInj : ∀ r x, Set.InjOn (labels r x) {a | 0 < (menu r x).mass a}) :
    ∃ A' : Learner X Y ((k+1)+(t+n)),
      Measurable (fun sx : LabeledSample X Y ((k+1)+(t+n)) × X => A' sx.1 sx.2) ∧
      ∀ (μ : Measure (X×Y)), IsProbabilityMeasure μ → ∀ ε κ : ℝ,
        (∀ f ∈ H,
          Integrable (fun q : (LabeledSample X Y t × E) × (X×Y) =>
            slotWeightedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2) ((measuredMenuSetup t μ seed).prod μ) ∧
          (∫ q, slotOmittedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2
            ∂(measuredMenuSetup t μ seed).prod μ) ≤ ε ∧
          (∫ q, slotWeightedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2
            ∂(measuredMenuSetup t μ seed).prod μ) ≤ κ) →
        measuredAgnosticExcess H μ A' ≤
          (poolGameRegretConstant+κ)*Real.sqrt ((v : ℝ)/((n:ℝ)+1)) + ε + 2/((k : ℝ)+1) :=
  exists_quantitative_deterministic_setupMenuLearner_of_measurableTrace hH hMeas
    (hCore.hasMeasurableFiniteMenuTrace hMeas) hN hv hvn k seed default defaultLabel
    labels menu hl hp hDefault hDefaultLabel hInj

end LeanPapers.DirectSums.Risk
