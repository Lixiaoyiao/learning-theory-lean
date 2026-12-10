import LeanPapers.DirectSums.Risk.FiniteHypothesisQuotient
import LeanPapers.DirectSums.Risk.CountableIIDMeasure

/-! A single jointly measurable learner for the finite-class, supported-label model. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace FiniteHypothesisQuotient

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {H : Set (X → Y)}

private theorem measurable_decide_set {Z : Type*} [MeasurableSpace Z]
    (p : Z → Prop) [DecidablePred p] (hp : MeasurableSet {z | p z}) :
    Measurable (fun z => decide (p z)) := by
  convert (Measurable.ite hp measurable_const measurable_const :
    Measurable (fun z => if p z then true else false)) using 1

theorem measurable_input [MeasurableEq Y] (hH : ∀ f ∈ H, Measurable f) :
    Measurable (input H) := by
  have h : Measurable (profile H) := measurable_pi_iff.mpr (fun q =>
    measurable_decide_set (fun x => q.1.val x = q.2.val x)
      (measurableSet_eq_fun (hH q.1.val q.1.property) (hH q.2.val q.2.property)))
  exact h.subtype_mk

theorem measurable_label [MeasurableEq Y] (hH : ∀ f ∈ H, Measurable f) :
    Measurable (label H) :=
  measurable_pi_iff.mpr (fun f => measurable_decide_set (fun z : X × Y => f.val z.1 = z.2)
    (measurableSet_eq_fun ((hH f.val f.property).comp measurable_fst) measurable_snd))

theorem measurable_decode [Finite ↥H] [MeasurableEq Y]
    (hH : ∀ f ∈ H, Measurable f) (default : ↥H) :
    Measurable (fun z : X × Label H => decode H default z.1 z.2) := by
  letI : MeasurableSpace ↥H := ⊤
  letI : MeasurableSingletonClass ↥H := ⟨fun _ => trivial⟩
  have hSelect : Measurable (fun u : Input H × Label H => select H default u.1 u.2) :=
    measurable_of_countable _
  have hEval : Measurable (fun u : ↥H × X => u.1.val u.2) :=
    measurable_from_prod_countable_right (fun f => hH f.val f.property)
  exact hEval.comp ((hSelect.comp (((measurable_input hH).comp measurable_fst).prodMk measurable_snd)).prodMk
    measurable_fst)

end FiniteHypothesisQuotient

open FiniteHypothesisQuotient

set_option maxHeartbeats 1200000 in
/-- The DS/Natarajan agnostic upper rate holds for a finite class of measurable
hypotheses on arbitrary measurable spaces, for every joint law supported on
pointwise class outputs. The learner is chosen uniformly before that law. -/
theorem exists_measurable_finiteClass_agnosticUpper_supportedLabels {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {H : Set (X → Y)} [Finite ↥H] (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f)
    {d v n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v)
    (hv : 0 < v) (hn : 0 < n) :
    ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ →
        (∀ᵐ z ∂μ, ∃ f : ↥H, f.val z.1 = z.2) →
        measuredAgnosticExcess H μ A ≤
          finiteAgnosticUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  let default : ↥H := ⟨hH.choose,hH.choose_spec⟩
  letI : Nonempty ↥H := ⟨default⟩
  obtain ⟨B,hBMeas,hB⟩ := exists_deterministic_countableMeasure_agnosticUpper
    (show (quotientClass H).Nonempty from Set.range_nonempty (encoded H)) hd (ds_atMost_quotient default hD)
    (natarajan_atMost_quotient default hN) hv hn
  let compress (z : X × Y) : Input H × Label H := (input H z.1,label H z)
  have hCompress : Measurable compress :=
    ((measurable_input hMeas).comp measurable_fst).prodMk (measurable_label hMeas)
  let A : Learner X Y n := fun s x => decode H default x (B (fun i => compress (s i)) (input H x))
  refine ⟨A,?_,fun μ hμ hMatch => ?_⟩
  · have hT : Measurable (fun v : LabeledSample X Y n × X => fun i => compress (v.1 i)) :=
      measurable_pi_iff.mpr (fun i => hCompress.comp ((measurable_pi_apply i).comp measurable_fst))
    have hp : Measurable (fun v : LabeledSample X Y n × X =>
        B (fun i => compress (v.1 i)) (input H v.2)) :=
      hBMeas.comp (hT.prodMk ((measurable_input hMeas).comp measurable_snd))
    exact (measurable_decode hMeas default).comp (measurable_snd.prodMk hp)
  letI : IsProbabilityMeasure μ := hμ
  let ν := μ.map compress
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hCompress.aemeasurable
  have hPop (f : ↥H) :
      (∫ z, error (encoded H f z.1) z.2 ∂ν) = ∫ z, error (f.val z.1) z.2 ∂μ := by
    rw [show ν = μ.map compress from rfl,integral_map hCompress.aemeasurable
      (measurable_of_countable (fun z : Input H × Label H => error (encoded H f z.1) z.2)).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all μ (error_encoded_eq H f))
  have hComp : ((fun g : Input H → Label H => ∫ z, error (g z.1) z.2 ∂ν) '' quotientClass H) =
      ((fun f : X → Y => ∫ z, error (f z.1) z.2 ∂μ) '' H) := by
    ext r
    constructor
    · rintro ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨f.val,f.property,(hPop f).symm⟩
    · rintro ⟨f,hf,rfl⟩
      exact ⟨encoded H ⟨f,hf⟩,⟨⟨f,hf⟩,rfl⟩,hPop ⟨f,hf⟩⟩
  have hPred :
      (∫ s : Fin (n+1) → X × Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ)) ≤
      (∫ s : Fin (n+1) → Input H × Label H, error (B (Fin.tail s) (s 0).1) (s 0).2
        ∂Measure.pi (fun _ => ν)) := by
    let P := Measure.pi (fun _ : Fin (n+1) => μ)
    let lifted (s : Fin (n+1) → X × Y) := fun i => compress (s i)
    let cost (s : Fin (n+1) → Input H × Label H) := error (B (Fin.tail s) (s 0).1) (s 0).2
    have hMap : P.map lifted = Measure.pi (fun _ : Fin (n+1) => ν) :=
      Measure.pi_map_pi (fun _ => hCompress.aemeasurable)
    have hLifted : Measurable lifted :=
      measurable_pi_iff.mpr (fun i => hCompress.comp (measurable_pi_apply i))
    change _ ≤ ∫ s, cost s ∂Measure.pi (fun _ : Fin (n+1) => ν)
    rw [← hMap,integral_map hLifted.aemeasurable (measurable_of_countable cost).aestronglyMeasurable]
    apply integral_mono_of_nonneg (ae_of_all P (fun _ => error_nonneg _ _))
    · refine (integrable_const (1 : ℝ)).mono'
        ((measurable_of_countable cost).comp hLifted).aestronglyMeasurable (ae_of_all P (fun s => ?_))
      change ‖cost (lifted s)‖ ≤ 1
      simp only [cost, Real.norm_eq_abs, abs_of_nonneg (error_nonneg _ _)]
      exact error_le_one _ _
    · have hAE : ∀ᵐ s ∂P, ∃ f : ↥H, f.val (s 0).1 = (s 0).2 :=
        (measurePreserving_eval (fun _ : Fin (n+1) => μ) 0).quasiMeasurePreserving.ae hMatch
      filter_upwards [hAE] with s hs
      exact error_decode_le_of_match H default (s 0).1 (s 0).2
        (B (Fin.tail (lifted s)) (input H (s 0).1)) hs
  have hFin := hB ν inferInstance
  unfold measuredAgnosticExcess at hFin ⊢
  rw [hComp] at hFin
  exact (sub_le_sub_right hPred _).trans hFin

end LeanPapers.DirectSums.Risk
