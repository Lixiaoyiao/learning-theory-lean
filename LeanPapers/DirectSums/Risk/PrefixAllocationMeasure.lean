import LeanPapers.DirectSums.Risk.CountablePrefixAllocation
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Dirac

/-! The allocated intervals define a probability measure at each observation. -/

open Set MeasureTheory
open scoped ENNReal BigOperators Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk.PrefixAllocation

variable {I X Y : Type*} [LinearOrder I]

/-- Length of the half-open interval clipped at unit total mass. -/
def clippedWeight (w : I → X → ℝ≥0∞) (i : I) (x : X) : ℝ≥0∞ :=
  min 1 (stop w i x) - min 1 (start w i x)

private theorem clipped_start_le_stop (w : I → X → ℝ≥0∞) (i : I) (x : X) :
    min 1 (start w i x) ≤ min 1 (stop w i x) := by
  apply min_le_min_left
  rw [stop_eq]
  exact le_self_add

theorem clippedWeight_toReal (w : I → X → ℝ≥0∞) (i : I) (x : X) :
    (clippedWeight w i x).toReal =
      (min 1 (stop w i x)).toReal - (min 1 (start w i x)).toReal := by
  exact ENNReal.toReal_sub_of_le (clipped_start_le_stop w i x)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))

theorem sum_clippedWeight_le (w : I → X → ℝ≥0∞) (x : X) (F : Finset I) :
    ∀ cap : ℝ≥0∞, (∀ i ∈ F, min 1 (stop w i x) ≤ cap) →
      ∑ i ∈ F, clippedWeight w i x ≤ cap := by
  induction F using Finset.induction_on_max with
  | empty =>
    intro cap _
    simp
  | insert i F hlt ih =>
    intro cap hcap
    rw [Finset.sum_insert (fun hi => (hlt i hi).false)]
    have hprev (j : I) (hj : j ∈ F) : min 1 (stop w j x) ≤ min 1 (start w i x) :=
      min_le_min_left 1 (ENNReal.tsum_mono_subtype (fun k => w k x)
        (fun _ hmem => lt_of_le_of_lt hmem (hlt j hj)))
    calc
      _ ≤ clippedWeight w i x + min 1 (start w i x) :=
        add_le_add_right (ih _ hprev) _
      _ = min 1 (stop w i x) := tsub_add_cancel_of_le (clipped_start_le_stop w i x)
      _ ≤ cap := hcap i (Finset.mem_insert_self _ _)

theorem tsum_clippedWeight_le_one (w : I → X → ℝ≥0∞) (x : X) :
    ∑' i, clippedWeight w i x ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun F => sum_clippedWeight_le w x F 1 (fun _ _ => min_le_left _ _)

theorem clippedWeight_firstWeight_eq_zero {eligible : I → X → Prop}
    {label : I → X → Y} {score : I → X → ℝ≥0∞} {i : I} {x : X}
    (h : ¬ firstLabel eligible label i x) :
    clippedWeight (firstWeight eligible label score) i x = 0 := by
  unfold clippedWeight
  rw [stop_eq, firstWeight, if_neg h, add_zero, tsub_self]

variable [MeasurableSpace Y]

/-- Place the clipped interval masses at their labels, and fill the residual
mass using a fixed probability measure. -/
def allocationMeasure (μ₀ : Measure Y) (w : I → X → ℝ≥0∞)
    (label : I → X → Y) (x : X) : Measure Y :=
  Measure.sum (fun i => clippedWeight w i x • Measure.dirac (label i x)) +
    (1 - ∑' i, clippedWeight w i x) • μ₀

theorem allocationMeasure_apply (μ₀ : Measure Y) (w : I → X → ℝ≥0∞)
    (label : I → X → Y) (x : X) {A : Set Y} (hA : MeasurableSet A) :
    allocationMeasure μ₀ w label x A =
      (∑' i, if label i x ∈ A then clippedWeight w i x else 0) +
        (1 - ∑' i, clippedWeight w i x) * μ₀ A := by
  rw [allocationMeasure, Measure.add_apply, Measure.sum_apply _ hA, Measure.smul_apply]
  congr 1
  congr 1
  funext i
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases hi : label i x ∈ A <;> simp [hi]

theorem allocationMeasure_isProbability (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    (w : I → X → ℝ≥0∞) (label : I → X → Y) (x : X) :
    IsProbabilityMeasure (allocationMeasure μ₀ w label x) := by
  constructor
  rw [allocationMeasure_apply μ₀ w label x MeasurableSet.univ, measure_univ, mul_one, add_comm]
  simpa only [Set.mem_univ, if_true] using tsub_add_cancel_of_le (tsum_clippedWeight_le_one w x)

variable [MeasurableSingletonClass Y]

/-- Any label with an eligible first occurrence gets exactly the allocated
mass, since repeats and the residual law have zero mass at that label. -/
theorem allocationMeasure_singleton_of_first (μ₀ : Measure Y)
    (h₀ : ∀ y : Y, μ₀ {y} = 0) {eligible : I → X → Prop} {label : I → X → Y}
    (score : I → X → ℝ≥0∞) {i : I} {x : X} (hi : firstLabel eligible label i x) :
    allocationMeasure μ₀ (firstWeight eligible label score) label x {label i x} =
      clippedWeight (firstWeight eligible label score) i x := by
  rw [allocationMeasure_apply _ _ _ _ (measurableSet_singleton _), h₀, mul_zero, add_zero]
  rw [tsum_eq_single i]
  · simp
  · intro j hji
    by_cases he : label j x = label i x
    · have hn : ¬ firstLabel eligible label j x := by
        intro hj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact hi.2 j hlt hj.1 he
        · exact hj.2 i hgt hi.1 he.symm
      simp only [Set.mem_singleton_iff, he, if_true, clippedWeight_firstWeight_eq_zero hn]
    · simp [he]

/-- If no compatible hypothesis supplies a label, the residual nonatomic
law and the clipped intervals both contribute zero at that point. -/
theorem allocationMeasure_singleton_of_missing (μ₀ : Measure Y)
    (h₀ : ∀ y : Y, μ₀ {y} = 0) {eligible : I → X → Prop} {label : I → X → Y}
    (score : I → X → ℝ≥0∞) {x : X} {y : Y} (h : ∀ j, eligible j x → label j x ≠ y) :
    allocationMeasure μ₀ (firstWeight eligible label score) label x {y} = 0 := by
  rw [allocationMeasure_apply _ _ _ _ (measurableSet_singleton _), h₀, mul_zero, add_zero]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  by_cases he : label j x = y
  · have hn : ¬ firstLabel eligible label j x := fun hj => h j hj.1 he
    simp only [Set.mem_singleton_iff, he, if_true, clippedWeight_firstWeight_eq_zero hn]
  · simp [he]

end LeanPapers.DirectSums.Risk.PrefixAllocation
