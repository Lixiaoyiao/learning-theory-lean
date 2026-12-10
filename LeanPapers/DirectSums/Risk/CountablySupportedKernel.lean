import LeanPapers.DirectSums.Risk.CountablySupportedRows
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac

/-! Recover a probability rule from the dominated row-and-label measures. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

variable {X A Y : Type*} [MeasurableSpace X]

def positiveLabels (ν : A × Y → Measure X) (a : A) : Set Y :=
  Function.support (fun b => ν (a,b) Set.univ)

theorem countable_positiveLabels {μ : Measure X} [IsFiniteMeasure μ]
    {ν : A × Y → Measure X} (h : RowBounds μ ν) (a : A) :
    (positiveLabels ν a).Countable := by
  apply Summable.countable_support_ennreal
  apply ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le (fun F => h a F ⟨Set.univ,MeasurableSet.univ⟩)

private def rawWeight (μ : Measure X) (ν : A × Y → Measure X)
    (a : A) (b : positiveLabels ν a) : X → ℝ≥0∞ :=
  (ν (a,b.val)).rnDeriv μ

private theorem measurable_rawWeight (μ : Measure X) (ν : A × Y → Measure X)
    (a : A) (b : positiveLabels ν a) : Measurable (rawWeight μ ν a b) :=
  Measure.measurable_rnDeriv _ _

private theorem setLIntegral_rawWeight {μ : Measure X} [IsFiniteMeasure μ]
    {ν : A × Y → Measure X} (h : RowBounds μ ν) (a : A) (b : positiveLabels ν a)
    {s : Set X} (hs : MeasurableSet s) :
    ∫⁻ x in s, rawWeight μ ν a b x ∂μ = ν (a,b.val) s := by
  letI : IsFiniteMeasure (ν (a,b.val)) :=
    ⟨(h.dominated (a,b.val) Set.univ).trans_lt (measure_lt_top μ _)⟩
  exact Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (h.dominated (a,b.val))) hs

private theorem ae_rawWeight_total_le_one {μ : Measure X} [IsFiniteMeasure μ]
    {ν : A × Y → Measure X} (h : RowBounds μ ν) (a : A) :
    ∀ᵐ x ∂μ, (∑' b : positiveLabels ν a, rawWeight μ ν a b x) ≤ 1 := by
  letI : Countable (positiveLabels ν a) := countable_positiveLabels h a
  let e : positiveLabels ν a ↪ Y := ⟨Subtype.val,Subtype.val_injective⟩
  have hF (F : Finset (positiveLabels ν a)) :
      (fun x => ∑ b ∈ F, rawWeight μ ν a b x) ≤ᵐ[μ] 1 := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Finset.measurable_sum F (fun b _ => measurable_rawWeight μ ν a b))
    intro s hs _
    change (∫⁻ x in s, ∑ b ∈ F, rawWeight μ ν a b x ∂μ) ≤
      ∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ
    rw [lintegral_finset_sum F (fun b _ => measurable_rawWeight μ ν a b),
      lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    simp only [setLIntegral_rawWeight h a _ hs]
    simpa only [Finset.sum_map] using h a (F.map e) ⟨s,hs⟩
  filter_upwards [ae_all_iff.mpr hF] with x hx
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le hx

/-- Retain the density masses wherever their total is at most one.
For each fixed row this discards mass only on a null set. -/
def rowWeight (μ : Measure X) (ν : A × Y → Measure X)
    (a : A) (b : positiveLabels ν a) (x : X) : ℝ≥0∞ :=
  if (∑' k, rawWeight μ ν a k x) ≤ 1 then rawWeight μ ν a b x else 0

private theorem rowWeight_total_le_one (μ : Measure X) (ν : A × Y → Measure X) (a : A) (x : X) :
    (∑' b : positiveLabels ν a, rowWeight μ ν a b x) ≤ 1 := by
  by_cases h : (∑' k, rawWeight μ ν a k x) ≤ 1
  · simpa only [rowWeight,if_pos h] using h
  · simp [rowWeight,h]

private theorem measurable_rowWeight {μ : Measure X} [IsFiniteMeasure μ]
    {ν : A × Y → Measure X} (h : RowBounds μ ν) (a : A) (b : positiveLabels ν a) :
    Measurable (rowWeight μ ν a b) := by
  letI : Countable (positiveLabels ν a) := countable_positiveLabels h a
  have hm : Measurable (fun x => ∑' k : positiveLabels ν a, rawWeight μ ν a k x) :=
    Measurable.ennreal_tsum (measurable_rawWeight μ ν a)
  exact Measurable.ite (measurableSet_le hm measurable_const)
    (measurable_rawWeight μ ν a b) measurable_const

variable [MeasurableSpace Y]

/-- The countably many positive columns of the row carry the retained
weights; any remaining mass is placed on a fixed label. -/
def rowKernel (μ : Measure X) (ν : A × Y → Measure X) (d : Y) (x : X) (a : A) : Measure Y :=
  Measure.sum (fun b : positiveLabels ν a => rowWeight μ ν a b x • Measure.dirac b.val) +
    (1-(∑' b : positiveLabels ν a, rowWeight μ ν a b x)) • Measure.dirac d

theorem rowKernel_apply (μ : Measure X) (ν : A × Y → Measure X) (d : Y) (x : X) (a : A)
    {s : Set Y} (hs : MeasurableSet s) :
    rowKernel μ ν d x a s =
      (∑' b : positiveLabels ν a, if b.val ∈ s then rowWeight μ ν a b x else 0) +
      (1-(∑' b : positiveLabels ν a, rowWeight μ ν a b x)) * Measure.dirac d s := by
  rw [rowKernel,Measure.add_apply,Measure.sum_apply _ hs,Measure.smul_apply]
  congr 1
  congr 1
  funext b
  rw [Measure.smul_apply,Measure.dirac_apply' _ hs,smul_eq_mul]
  by_cases hb : b.val ∈ s <;> simp [hb]

theorem rowKernel_isProbability (μ : Measure X) (ν : A × Y → Measure X) (d : Y) (x : X) (a : A) :
    IsProbabilityMeasure (rowKernel μ ν d x a) := by
  constructor
  rw [rowKernel_apply _ _ _ _ _ MeasurableSet.univ,measure_univ,mul_one,add_comm]
  simpa only [Set.mem_univ,if_true] using tsub_add_cancel_of_le (rowWeight_total_le_one μ ν a x)

variable [MeasurableSingletonClass Y]

theorem measurable_rowKernel_singleton {μ : Measure X} [IsFiniteMeasure μ]
    {ν : A × Y → Measure X} (h : RowBounds μ ν) (d : Y) (a : A) (b : Y) :
    Measurable (fun x => rowKernel μ ν d x a {b}) := by
  letI : Countable (positiveLabels ν a) := countable_positiveLabels h a
  simp_rw [rowKernel_apply _ _ _ _ _ (MeasurableSet.singleton b)]
  apply Measurable.add
  · apply Measurable.ennreal_tsum
    intro k
    by_cases he : k.val ∈ ({b} : Set Y)
    · simpa only [if_pos he] using measurable_rowWeight h a k
    · simp only [if_neg he]
      exact measurable_const
  · exact (measurable_const.sub (Measurable.ennreal_tsum (measurable_rowWeight h a))).mul measurable_const

theorem measure_le_rowKernel_setLIntegral {μ : Measure X} [IsFiniteMeasure μ]
    {ν : A × Y → Measure X} (h : RowBounds μ ν) (d : Y) (a : A) (b : Y)
    {s : Set X} (hs : MeasurableSet s) :
    ν (a,b) s ≤ ∫⁻ x in s, rowKernel μ ν d x a {b} ∂μ := by
  by_cases hPos : b ∈ positiveLabels ν a
  · let j : positiveLabels ν a := ⟨b,hPos⟩
    rw [← setLIntegral_rawWeight h a j hs]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (ae_rawWeight_total_le_one h a)] with x hx
    have hHit : rowWeight μ ν a j x = rawWeight μ ν a j x := if_pos hx
    rw [← hHit,rowKernel_apply _ _ _ _ _ (MeasurableSet.singleton b)]
    refine le_add_right (le_trans ?_ (ENNReal.le_tsum j))
    simp [j]
  · have he : ν (a,b) = 0 := Measure.measure_univ_eq_zero.mp (not_ne_iff.mp hPos)
    simp [he]

end LeanPapers.DirectSums.Risk.CountablySupported
