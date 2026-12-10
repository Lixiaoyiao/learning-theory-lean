import LeanPapers.DirectSums.Risk.CountablePrefixAllocation
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Strict-majority rounding of the countable-prefix label allocation. -/

open Set MeasureTheory Filter
open scoped ENNReal BigOperators Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk.PrefixAllocation

variable {I X Y A : Type*} [LinearOrder I]

/-- The length of a clipped allocation interval. -/
def intervalLength (w : I → X → ℝ≥0∞) (i : I) (x : X) : ℝ :=
  (min 1 (stop w i x)).toReal - (min 1 (start w i x)).toReal

private theorem clipped_endpoint_finite (a : ℝ≥0∞) : min 1 a ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)

private theorem clipped_endpoint_le_one (a : ℝ≥0∞) : (min 1 a).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left (1 : ℝ≥0∞) a)

/-- The allocations across the entire indexed family admit at most one
strict majority, without a global constraint on the raw scores. -/
theorem intervalLength_strictMajority_unique {w : I → X → ℝ≥0∞} {x : X} {i j : I}
    (hi : (1/2 : ℝ) < intervalLength w i x) (hj : (1/2 : ℝ) < intervalLength w j x) :
    i = j := by
  have notBoth {a b : I} (hab : a < b)
      (ha : (1/2 : ℝ) < intervalLength w a x) (hb : (1/2 : ℝ) < intervalLength w b x) : False := by
    have hOrd : stop w a x ≤ start w b x :=
      ENNReal.tsum_mono_subtype (fun k => w k x) (fun _ hk => lt_of_le_of_lt hk hab)
    have hClip : (min 1 (stop w a x)).toReal ≤ (min 1 (start w b x)).toReal :=
      ENNReal.toReal_mono (clipped_endpoint_finite _) (min_le_min_left _ hOrd)
    have hNonneg : 0 ≤ (min 1 (start w a x)).toReal := ENNReal.toReal_nonneg
    have hEnd := clipped_endpoint_le_one (stop w b x)
    unfold intervalLength at ha hb
    linarith
  rcases lt_trichotomy i j with h | h | h
  · exact (notBoth h hi hj).elim
  · exact h
  · exact (notBoth h hj hi).elim

theorem firstLabel_of_majority {eligible : I → X → Prop} {label : I → X → Y}
    {score : I → X → ℝ≥0∞} {i : I} {x : X}
    (h : (1/2 : ℝ) < intervalLength (firstWeight eligible label score) i x) :
    firstLabel eligible label i x := by
  by_contra hn
  have hz : firstWeight eligible label score i x = 0 := if_neg hn
  rw [intervalLength,stop_eq,hz,add_zero,sub_self] at h
  norm_num at h

private def chooseLabel [WellFoundedLT I] (candidates : Set I) (labels : I → Y)
    (fallback : Y) : Y :=
  if h : candidates.Nonempty then labels (wellFounded_lt.min candidates h) else fallback

/-- First strict-majority label, with a fallback when all allocations
have length at most one half. -/
def majorityLabel [WellFoundedLT I] (eligible : I → X → Prop) (label : I → X → Y)
    (score : I → X → ℝ≥0∞) (fallback : X → Y) (x : X) : Y :=
  chooseLabel {i | (1/2 : ℝ) < intervalLength (firstWeight eligible label score) i x}
    (fun i => label i x) (fallback x)

theorem majorityLabel_of_long_interval [WellFoundedLT I]
    {eligible : I → X → Prop} {label : I → X → Y} {score : I → X → ℝ≥0∞}
    {fallback : X → Y} {x : X} {i : I}
    (hi : (1/2 : ℝ) < intervalLength (firstWeight eligible label score) i x) :
    majorityLabel eligible label score fallback x = label i x := by
  let S : Set I := {j | (1/2 : ℝ) < intervalLength (firstWeight eligible label score) j x}
  have hS : S.Nonempty := ⟨i,hi⟩
  have he : wellFounded_lt.min S hS = i :=
    intervalLength_strictMajority_unique (wellFounded_lt.min_mem S hS) hi
  change chooseLabel S (fun j => label j x) (fallback x) = _
  rw [chooseLabel,dif_pos hS,he]

theorem majorityLabel_congr_at [WellFoundedLT I]
    {eligible eligible' : I → X → Prop} {label : I → X → Y} {score : I → X → ℝ≥0∞}
    {fallback fallback' : X → Y} {x : X}
    (hE : ∀ j, eligible j x ↔ eligible' j x) (hF : fallback x = fallback' x) :
    majorityLabel eligible label score fallback x = majorityLabel eligible' label score fallback' x := by
  have hw (j : I) : firstWeight eligible label score j x = firstWeight eligible' label score j x := by
    have hj : firstLabel eligible label j x ↔ firstLabel eligible' label j x := by
      simp only [firstLabel,hE]
    by_cases h : firstLabel eligible label j x
    · simp only [firstWeight,if_pos h,if_pos (hj.mp h)]
    · simp only [firstWeight,if_neg h,if_neg (fun h' => h (hj.mpr h'))]
  have hEq : ({i | (1/2 : ℝ) < intervalLength (firstWeight eligible label score) i x} : Set I) =
      {i | (1/2 : ℝ) < intervalLength (firstWeight eligible' label score) i x} := by
    ext i
    simp only [mem_setOf_eq,intervalLength,stop,start,hw]
  unfold majorityLabel
  rw [hEq,hF]

/-- Along an eligible target's path, if the fallback is wrong, success
is decided by a strict-majority search in that target's own prefix. -/
theorem majorityLabel_success_iff_prefix [WellFoundedLT I]
    {eligible : I → X → Prop} {label : I → X → Y} {score : I → X → ℝ≥0∞}
    {fallback : X → Y} {x : X} {i : I} (hi : eligible i x)
    (hF : fallback x ≠ label i x) :
    majorityLabel eligible label score fallback x = label i x ↔
      ∃ j : Iic i, (1/2 : ℝ) < intervalLength (firstWeight eligible label score) j.val x ∧
        label j.val x = label i x := by
  let S : Set I := {j | (1/2 : ℝ) < intervalLength (firstWeight eligible label score) j x}
  constructor
  · intro h
    by_cases hS : S.Nonempty
    · let j := wellFounded_lt.min S hS
      have hj : (1/2 : ℝ) < intervalLength (firstWeight eligible label score) j x :=
        wellFounded_lt.min_mem S hS
      have he := (majorityLabel_of_long_interval (fallback := fallback) hj).symm.trans h
      have hjle : j ≤ i := le_of_not_gt (fun hij => (firstLabel_of_majority hj).2 i hij hi he.symm)
      exact ⟨⟨j,hjle⟩,hj,he⟩
    · have hf : majorityLabel eligible label score fallback x = fallback x := by
        change chooseLabel S (fun j => label j x) (fallback x) = _
        rw [chooseLabel,dif_neg hS]
      exact (hF (hf.symm.trans h)).elim
  · rintro ⟨j,hj,hLabel⟩
    exact (majorityLabel_of_long_interval hj).trans hLabel

/-- Depending on the observed training transcript, the rule allocates only
to compatible targets. -/
def transcriptMajority [WellFoundedLT I] (train : I → X → A) (label : I → X → Y)
    (score : I → X → ℝ≥0∞) (fallback : A → X → Y) (record : A) (x : X) : Y :=
  majorityLabel (fun j z => train j z = record) label score (fallback record) x

theorem transcriptMajority_on_target [WellFoundedLT I] (train : I → X → A)
    (label : I → X → Y) (score : I → X → ℝ≥0∞) (fallback : A → X → Y) (i : I) (x : X) :
    transcriptMajority train label score fallback (train i x) x =
      majorityLabel (fun j z => train j z = train i z) label score (fun z => fallback (train i z) z) x :=
  majorityLabel_congr_at (fun _ => Iff.rfl) rfl

/-- A target whose interval allocation has its full score and exceeds one
half is correctly labeled by the shared transcript rule. -/
theorem transcriptMajority_of_target_interval [WellFoundedLT I] (train : I → X → A)
    (label : I → X → Y) (score : I → X → ℝ≥0∞) (fallback : A → X → Y) {i : I} {x : X}
    (hScore : (1/2 : ℝ) < (score i x).toReal)
    (hInterval : ∃ j, label j x = label i x ∧
      intervalLength (firstWeight (fun k z => train k z = train i z) label score) j x = (score i x).toReal) :
    transcriptMajority train label score fallback (train i x) x = label i x := by
  obtain ⟨j,hLabel,hLength⟩ := hInterval
  rw [transcriptMajority_on_target]
  have hLong : (1/2 : ℝ) < intervalLength
      (firstWeight (fun k z => train k z = train i z) label score) j x := by
    rw [hLength]
    exact hScore
  exact (majorityLabel_of_long_interval hLong).trans hLabel

private theorem firstWeight_measurable_of_equalities [MeasurableSpace X]
    {eligible : I → X → Prop} {label : I → X → Y} {score : I → X → ℝ≥0∞}
    (i : I) [Countable (Iio i)] (hE : ∀ j, MeasurableSet {x | eligible j x})
    (hL : ∀ j k, MeasurableSet {x | label j x = label k x}) (hS : Measurable (score i)) :
    Measurable (firstWeight eligible label score i) := by
  let F (j : Iio i) : Set X := {x | eligible j.val x} ∩ {x | label j.val x = label i x}
  have hF (j : Iio i) : MeasurableSet (F j) := (hE j.val).inter (hL j.val i)
  have hEq : {x | firstLabel eligible label i x} = {x | eligible i x} \ ⋃ j, F j := by
    ext x
    simp only [firstLabel,F,mem_setOf_eq,mem_diff,mem_iUnion,mem_inter_iff,not_exists]
    constructor
    · rintro ⟨hi,hPrev⟩
      exact ⟨hi,fun j ⟨hj,he⟩ => hPrev j.val j.property hj he⟩
    · rintro ⟨hi,hPrev⟩
      exact ⟨hi,fun j hj hJ he => hPrev ⟨j,hj⟩ ⟨hJ,he⟩⟩
  exact Measurable.ite (hEq ▸ (hE i).diff (MeasurableSet.iUnion hF)) hS measurable_const

theorem intervalLength_measurable [MeasurableSpace X] (w : I → X → ℝ≥0∞) (i : I)
    [Countable (Iio i)] (hw : ∀ j, Measurable (w j)) :
    Measurable (intervalLength w i) :=
  (ENNReal.measurable_toReal.comp (measurable_const.min (stop_measurable w i hw))).sub
    (ENNReal.measurable_toReal.comp (measurable_const.min (start_measurable w i hw)))

/-- Targetwise success is completed-measurable when the fallback is
almost surely wrong along the fixed target's path. -/
theorem transcriptMajority_success_aemeasurable [WellFoundedLT I] [MeasurableSpace X]
    (μ : Measure X) (train : I → X → A) (label : I → X → Y) (score : I → X → ℝ≥0∞)
    (fallback : A → X → Y) (hPrefix : ∀ i : I, Countable (Iic i))
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    (hS : ∀ i, Measurable (score i)) (i : I)
    (hFallback : ∀ᵐ x ∂μ, fallback (train i x) x ≠ label i x) :
    AEMeasurable (fun x => if transcriptMajority train label score fallback (train i x) x =
      label i x then (1 : ℝ≥0∞) else 0) μ := by
  classical
  letI : Countable (Iic i) := hPrefix i
  letI hBelow (j : I) : Countable (Iio j) := by
    letI : Countable (Iic j) := hPrefix j
    let f (k : Iio j) : Iic j := ⟨k.val,k.property.le⟩
    exact Function.Injective.countable (f := f) (fun _ _ he =>
      Subtype.ext (congrArg (fun u : Iic j => u.val) he))
  let eligible (j : I) (x : X) := train j x = train i x
  let w := firstWeight eligible label score
  have hw (j) : Measurable (w j) := firstWeight_measurable_of_equalities j
    (fun k => hT k i) hL (hS j)
  let S : Set X := ⋃ j : Iic i,
    {x | (1/2 : ℝ) < intervalLength w j.val x} ∩ {x | label j.val x = label i x}
  have hM : MeasurableSet S :=
    MeasurableSet.iUnion (fun j => (measurableSet_lt measurable_const
      (intervalLength_measurable w j.val hw)).inter (hL j.val i))
  have hIndicator : Measurable (fun x => if x ∈ S then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite hM measurable_const measurable_const
  apply hIndicator.aemeasurable.congr
  filter_upwards [hFallback] with x hx
  have hEq : (transcriptMajority train label score fallback (train i x) x = label i x) ↔ x ∈ S := by
    rw [transcriptMajority_on_target]
    simpa only [S,mem_iUnion,mem_inter_iff,mem_setOf_eq,w,eligible] using
      (majorityLabel_success_iff_prefix (score := score) (eligible := eligible)
        (x := x) (i := i) rfl hx)
  by_cases h : x ∈ S
  · rw [if_pos h,if_pos (hEq.mpr h)]
  · rw [if_neg h,if_neg (fun hp => h (hEq.mp hp))]

/-- Strict-majority rounding has pointwise error at most twice the allocated
failure probability on every path with its prescribed interval length. -/
theorem transcriptMajority_error_le_two [WellFoundedLT I] (train : I → X → A)
    (label : I → X → Y) (score : I → X → ℝ≥0∞) (fallback : A → X → Y)
    {i : I} {x : X} (hOne : score i x ≤ 1)
    (hInterval : ∃ j, label j x = label i x ∧
      intervalLength (firstWeight (fun k z => train k z = train i z) label score) j x = (score i x).toReal) :
    (if transcriptMajority train label score fallback (train i x) x = label i x then 0 else 1 : ℝ≥0∞)
      ≤ 2*(1-score i x) := by
  classical
  by_cases hEq : transcriptMajority train label score fallback (train i x) x = label i x
  · rw [if_pos hEq]
    exact zero_le _
  · rw [if_neg hEq]
    have hReal : (score i x).toReal ≤ 1/2 := le_of_not_gt (fun h =>
      hEq (transcriptMajority_of_target_interval train label score fallback h hInterval))
    have hF : score i x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hOne
    have hHalf : score i x ≤ (1/2 : ℝ≥0∞) :=
      (ENNReal.toReal_le_toReal hF (by simp)).mp (by simpa only
        [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using hReal)
    calc
      1 = 2*(1-(1/2 : ℝ≥0∞)) := by
        rw [ENNReal.sub_half ENNReal.one_ne_top,two_mul,ENNReal.add_halves]
      _ ≤ _ := mul_le_mul_right (tsub_le_tsub_left hHalf 1) 2

/-- On a probability law the rounded predictor's integrated error is at
most double the integrated failure probability of its success score. -/
theorem transcriptMajority_risk_le_two [WellFoundedLT I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (score : I → X → ℝ≥0∞) (fallback : A → X → Y) (i : I)
    (hMeas : AEMeasurable (score i) μ) (hOne : ∀ᵐ x ∂μ, score i x ≤ 1)
    (hInterval : ∀ᵐ x ∂μ, ∃ j, label j x = label i x ∧
      intervalLength (firstWeight (fun k z => train k z = train i z) label score) j x = (score i x).toReal) :
    (∫⁻ x, (if transcriptMajority train label score fallback (train i x) x = label i x
      then 0 else 1 : ℝ≥0∞) ∂μ) ≤ 2*(1-∫⁻ x, score i x ∂μ) := by
  have hScoreInt : (∫⁻ x, score i x ∂μ) ≠ ∞ := by
    have h : (∫⁻ x, score i x ∂μ) ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae hOne
    rw [lintegral_const,measure_univ,mul_one] at h
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  calc
    _ ≤ ∫⁻ x, 2*(1-score i x) ∂μ := lintegral_mono_ae (by
      filter_upwards [hOne,hInterval] with x hS hI
      exact transcriptMajority_error_le_two train label score fallback hS hI)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by simp),lintegral_sub' hMeas hScoreInt hOne,
        lintegral_const,measure_univ,mul_one]

end LeanPapers.DirectSums.Risk.PrefixAllocation

