import LeanPapers.DirectSums.Risk.CountablySupportedIID
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! Deterministic strict-majority rounding for countable label spaces. -/

open Set MeasureTheory Filter
open scoped ENNReal Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Y : Type*}

private def strictWinner (p : Y → ℝ) (b : Y) : Prop :=
  1/2 < p b ∧ ∀ c, c ≠ b → p c ≤ 1/2

private theorem strictWinner_unique {p : Y → ℝ} {b c : Y}
    (hb : strictWinner p b) (hc : strictWinner p c) : b = c := by
  by_contra hn
  exact (not_le_of_gt hc.1) (hb.2 c (Ne.symm hn))

/-- Use the unique label of mass strictly greater than one half, if
one exists. The same construction is defined for arbitrary score arrays. -/
def chooseStrictMajority (default : Y) (p : Y → ℝ) : Y :=
  if h : ∃ b, strictWinner p b then h.choose else default

private theorem chooseStrictMajority_eq_iff (default : Y) (p : Y → ℝ) (b : Y) :
    chooseStrictMajority default p = b ↔
      strictWinner p b ∨ (¬ (∃ c, strictWinner p c) ∧ default = b) := by
  by_cases he : ∃ c, strictWinner p c
  · rw [chooseStrictMajority,dif_pos he]
    constructor
    · intro h
      exact Or.inl (h ▸ he.choose_spec)
    · rintro (h | ⟨h,_⟩)
      · exact strictWinner_unique he.choose_spec h
      · exact (h he).elim
  · simp [chooseStrictMajority,he,show ¬ strictWinner p b from fun h => he ⟨b,h⟩]

private theorem chooseStrictMajority_measurable {X : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y] [MeasurableEq Y]
    (default : Y) (p : Y → X → ℝ) (hp : ∀ b, Measurable (p b)) :
    Measurable (fun x => chooseStrictMajority default (fun b => p b x)) := by
  apply measurable_to_countable'
  intro b
  have hWins (y : Y) : MeasurableSet {x | strictWinner (fun k => p k x) y} := by
    have hEq : {x | strictWinner (fun k => p k x) y} =
        {x | 1/2 < p y x} ∩ ⋂ c : Y, ⋂ (_ : c ≠ y), {x | p c x ≤ 1/2} := by
      ext x
      simp only [strictWinner,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    rw [hEq]
    exact (measurableSet_lt measurable_const (hp y)).inter
      (MeasurableSet.iInter (fun c => MeasurableSet.iInter (fun _ => measurableSet_le (hp c) measurable_const)))
  have hNone : MeasurableSet {x | ¬∃ c, strictWinner (fun k => p k x) c} := by
    have hEq : {x | ¬∃ c, strictWinner (fun k => p k x) c} =
        (⋃ c : Y, {x | strictWinner (fun k => p k x) c})ᶜ := by
      ext x
      simp
    rw [hEq]
    exact (MeasurableSet.iUnion hWins).compl
  have hEq : {x | chooseStrictMajority default (fun k => p k x) = b} =
      {x | strictWinner (fun k => p k x) b} ∪
        ({x | ¬∃ c, strictWinner (fun k => p k x) c} ∩ {x | default = b}) := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,chooseStrictMajority_eq_iff]
  change MeasurableSet {x | chooseStrictMajority default (fun k => p k x) = b}
  rw [hEq]
  exact (hWins b).union (hNone.inter (measurableSet_eq_fun measurable_const measurable_const))

private theorem chooseStrictMajority_aemeasurable {X : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y] [MeasurableEq Y]
    {μ : Measure X} (default : Y) (p : Y → X → ℝ) (hp : ∀ b, AEMeasurable (p b) μ) :
    AEMeasurable (fun x => chooseStrictMajority default (fun b => p b x)) μ := by
  let q (b : Y) := (hp b).mk (p b)
  have hq (b : Y) : Measurable (q b) := (hp b).measurable_mk
  have hBoth : ∀ᵐ x ∂μ, ∀ b, p b x = q b x :=
    ae_all_iff.mpr (fun b => (hp b).ae_eq_mk)
  apply (chooseStrictMajority_measurable default q hq).aemeasurable.congr
  filter_upwards [hBoth] with x hx
  exact congrArg (chooseStrictMajority default) (funext (fun b => (hx b).symm))

private theorem measure_strictWinner_of_mass_gt_half [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {b : Y} (h : 1/2 < ν.real {b}) :
    strictWinner (fun c => ν.real {c}) b := by
  refine ⟨h,fun c hc => ?_⟩
  have hd : Disjoint ({b} : Set Y) {c} := Set.disjoint_singleton.mpr hc.symm
  have hSum : ν {b} + ν {c} ≤ 1 := by
    rw [← measure_union hd (measurableSet_singleton _)]
    exact prob_le_one
  have hr : ν.real {b}+ν.real {c} ≤ 1 := by
    simpa only [measureReal_def,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hSum
  linarith

private theorem kernel_error_le_two [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (default b : Y) :
    (if chooseStrictMajority default (fun c => ν.real {c}) = b then 0 else 1 : ℝ≥0∞)
      ≤ 2*(1-ν {b}) := by
  classical
  by_cases h : chooseStrictMajority default (fun c => ν.real {c}) = b
  · rw [if_pos h]
    exact zero_le _
  · rw [if_neg h]
    have hr : ν.real {b} ≤ 1/2 := by
      apply le_of_not_gt
      intro hg
      exact h ((chooseStrictMajority_eq_iff _ _ _).mpr (Or.inl (measure_strictWinner_of_mass_gt_half ν hg)))
    have hHalf : ν {b} ≤ (1/2 : ℝ≥0∞) :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).mp (by
        simpa only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,measureReal_def] using hr)
    calc
      1 = 2*(1-(1/2 : ℝ≥0∞)) := by
        rw [ENNReal.sub_half ENNReal.one_ne_top,two_mul,ENNReal.add_halves]
      _ ≤ _ := mul_le_mul_right (tsub_le_tsub_left hHalf 1) 2

/-- Round a targetwise randomized law with countable labels to a real
deterministic prediction rule. Coordinate measurability along the observed
row suffices, and no joint kernel measurability is required. -/
theorem exists_deterministic_majority_of_countable_label_law {I X A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y] [MeasurableEq Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hL : ∀ i, Measurable (label i)) (default : Y) (K : X → A → Measure Y)
    (hK : FinitePrior.Admissible μ (fun x i => train i x) (fun x i => label i x) K)
    (hRow : ∀ i b, AEMeasurable (fun x => (K x (train i x)).real {b}) μ)
    {a : ℝ} (hAcc : ∀ i, a ≤ FinitePrior.targetAccuracy μ (fun x i => train i x)
      (fun x i => label i x) K i) :
    ∃ predict : A → X → Y, ∀ i,
      AEMeasurable (fun x => if predict (train i x) x = label i x then (1 : ℝ≥0∞) else 0) μ ∧
      (∫⁻ x, (if predict (train i x) x = label i x then (0 : ℝ≥0∞) else 1) ∂μ)
        ≤ 2*(1-ENNReal.ofReal a) := by
  classical
  let predict (o : A) (x : X) := chooseStrictMajority default (fun b => (K x o).real {b})
  refine ⟨predict,fun i => ⟨?_,?_⟩⟩
  · have hPred : AEMeasurable (fun x => predict (train i x) x) μ :=
      chooseStrictMajority_aemeasurable default (fun b x => (K x (train i x)).real {b}) (hRow i)
    let g := hPred.mk (fun x => predict (train i x) x)
    have hDiag : MeasurableSet {x | g x = label i x} :=
      measurableSet_eq_fun hPred.measurable_mk (hL i)
    have hg : Measurable (fun x => if g x = label i x then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite hDiag measurable_const measurable_const
    apply hg.aemeasurable.congr
    filter_upwards [hPred.ae_eq_mk] with x hx
    change predict (train i x) x = g x at hx
    simp only [hx]
  · let w (x : X) := K x (train i x) {label i x}
    have hUnit (x : X) : w x ≤ 1 := by
      letI := hK.1 x (train i x)
      exact prob_le_one
    have hM : AEMeasurable w μ := by
      have hm := ENNReal.measurable_ofReal.comp_aemeasurable (hK.2 i).aemeasurable
      apply hm.congr
      filter_upwards with x
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hUnit x))
    have hInt : (∫⁻ x, w x ∂μ) ≠ ∞ := by
      have hb := lintegral_mono (μ := μ) (f := w) (g := fun _ => (1 : ℝ≥0∞)) hUnit
      rw [lintegral_const,measure_univ,mul_one] at hb
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hb
    have ha : ENNReal.ofReal a ≤ ∫⁻ x, w x ∂μ := by
      apply (ENNReal.ofReal_le_iff_le_toReal hInt).mpr
      rw [← integral_toReal hM (ae_of_all _ (fun x => (hUnit x).trans_lt ENNReal.one_lt_top))]
      exact hAcc i
    calc
      _ ≤ ∫⁻ x, 2*(1-w x) ∂μ := lintegral_mono (fun x => by
        letI := hK.1 x (train i x)
        exact kernel_error_le_two (K x (train i x)) default (label i x))
      _ = 2*(1-∫⁻ x, w x ∂μ) := by
        rw [lintegral_const_mul' _ _ (by simp),lintegral_sub' hM hInt (ae_of_all _ hUnit),
          lintegral_const,measure_univ,mul_one]
      _ ≤ _ := mul_le_mul_right (tsub_le_tsub_left ha 1) 2

/-- With countable labels, deterministic majority rounding attains twice
the finite-prior error threshold for any iid input marginal. The theorem
uses no continuum hypothesis and applies to arbitrary classes of
measurable concepts. -/
theorem iid_exists_targetwise_majority_countable_labels {I X : Type*}
    [Nonempty I] [MeasurableSpace X] [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] [MeasurableEq Y]
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) (h : I → X → Y)
    (hM : ∀ i, Measurable (h i)) (default : Y)
    {a : ℝ} (ha : a < sInf (FinitePrior.finitePriorValues
      (Measure.pi (fun _ : Fin (n+1) => D)) (FinitePrior.trainingPath h) (FinitePrior.testPath h))) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    ∃ predict : (Fin n → Y) → (Fin (n+1) → X) → Y, ∀ i : I,
      AEMeasurable (fun z => if predict (FinitePrior.trainingPath h z i) z = h i (z 0)
        then (1 : ℝ≥0∞) else 0) μ ∧
      (∫⁻ z, (if predict (FinitePrior.trainingPath h z i) z = h i (z 0)
        then (0 : ℝ≥0∞) else 1) ∂μ) ≤ 2*(1-ENNReal.ofReal a) := by
  letI : Nonempty Y := ⟨default⟩
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  let train (i : I) (z : Fin (n+1) → X) := FinitePrior.trainingPath h z i
  let lab (i : I) (z : Fin (n+1) → X) := FinitePrior.testPath h z i
  obtain ⟨hT,hL⟩ := FinitePrior.iid_measurable_agreement (n := n) h
    (fun i j => measurableSet_eq_fun (hM i) (hM j))
  have hTr (i : I) : Measurable (train i) :=
    measurable_pi_iff.mpr (fun j => (hM i).comp (measurable_pi_apply j.succ))
  have hLa (i : I) : Measurable (lab i) := (hM i).comp (measurable_pi_apply 0)
  have hSupp (i : I) : CountablySupported.HasCountableSupport μ (CountablySupported.pairedPath train lab i) :=
    ⟨Set.univ,Set.to_countable _,ae_of_all _ (fun _ => Set.mem_univ _)⟩
  obtain ⟨K,hK,hAcc,hRow⟩ := CountablySupported.exists_supported_rule_of_lt_finitePriors μ train lab hT hL
    (fun i o => (measurableSet_singleton o).preimage (hTr i))
    (fun i y => (measurableSet_singleton y).preimage (hLa i)) hSupp ha
  exact exists_deterministic_majority_of_countable_label_law μ train lab hLa default K hK
    (fun i y => (hRow i y).aemeasurable) hAcc

end LeanPapers.DirectSums.Risk

