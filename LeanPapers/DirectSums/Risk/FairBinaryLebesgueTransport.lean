import LeanPapers.DirectSums.Risk.RandomCoordinateNullGap
import LeanPapers.DirectSums.Risk.BinaryNullCoverCompleteness
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.CDF

/-! Transport the fair binary null-preimage criterion to Lebesgue measure. -/

namespace LeanPapers.DirectSums.Risk

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Cardinal unitInterval

noncomputable section

private theorem continuous_atomlessCdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [StieltjesFunction.rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf μ,measure_singleton] at h
  have hle : cdf μ x ≤ Function.leftLim (cdf μ) x := by
    exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm)
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) hle

private def cdfUnit (μ : Measure ℝ) (x : ℝ) : I :=
  ⟨cdf μ x,cdf_nonneg μ x,cdf_le_one μ x⟩

private theorem cdfUnit_preimage_measure {μ : Measure ℝ} [IsProbabilityMeasure μ] [NoAtoms μ]
    (t : I) (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1) :
    μ (cdfUnit μ ⁻¹' Iic t) = ENNReal.ofReal (t : ℝ) := by
  let s : Set ℝ := {x | cdf μ x ≤ (t : ℝ)}
  have hF := continuous_atomlessCdf μ
  have hL : ∀ᶠ x in atBot, cdf μ x < (t : ℝ) :=
    (tendsto_cdf_atBot μ).eventually (gt_mem_nhds ht)
  have hU : ∀ᶠ x in atTop, (t : ℝ) < cdf μ x :=
    (tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht')
  obtain ⟨l,hl⟩ := hL.exists
  obtain ⟨u,hu⟩ := hU.exists
  have hne : s.Nonempty := ⟨l,hl.le⟩
  have hb : BddAbove s := ⟨u,fun x hx =>
    le_of_not_gt (fun h => (hu.trans_le ((monotone_cdf μ) h.le)).not_ge hx)⟩
  let q := sSup s
  have hClosed : IsClosed s := isClosed_le hF continuous_const
  have hq : q ∈ s := by
    rw [← hClosed.closure_eq]
    exact csSup_mem_closure hne hb
  have hValue : cdf μ q = (t : ℝ) := by
    refine le_antisymm hq (le_of_not_gt fun h => ?_)
    have hOpen : IsOpen {x | cdf μ x < (t : ℝ)} := isOpen_lt hF continuous_const
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOpen q h
    have hnear : q+ε/2 ∈ Metric.ball q ε := by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
      linarith
    have hp : cdf μ (q+ε/2) < (t : ℝ) := hball hnear
    have hp' : q+ε/2 ∈ s := hp.le
    exact (lt_of_le_of_lt (le_csSup hb hp') (by linarith : q < q+ε/2)).false
  have he : cdfUnit μ ⁻¹' Iic t = Iic q := by
    ext x
    exact ⟨fun hx => le_csSup hb hx,fun hx => ((monotone_cdf μ) hx).trans hq⟩
  rw [he,← ofReal_cdf μ q,hValue]

/-- The CDF of an atomless real law has a uniform distribution on `[0,1]`. -/
private theorem measurePreserving_cdfUnit (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    MeasurePreserving (cdfUnit μ) μ volume := by
  have hm : Measurable (cdfUnit μ) := (continuous_atomlessCdf μ).measurable.subtype_mk
  refine ⟨hm,?_⟩
  haveI : IsProbabilityMeasure (μ.map (cdfUnit μ)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hm measurableSet_Iic,unitInterval.volume_Iic]
  rcases eq_or_lt_of_le t.property.1 with ht|ht
  · have ht0 : (t : ℝ) = 0 := ht.symm
    rw [ht0,ENNReal.ofReal_zero]
    by_contra! hn
    let p := μ (cdfUnit μ ⁻¹' Iic t)
    have hp : 0 < p.toReal := ENNReal.toReal_pos hn (measure_ne_top μ _)
    have hp' : p.toReal ≤ 1 := by
      have he := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (prob_le_one (μ := μ) (s := cdfUnit μ ⁻¹' Iic t))
      simpa only [ENNReal.toReal_one] using he
    let t' : I := ⟨p.toReal/2,by linarith,by linarith⟩
    have hle : p ≤ ENNReal.ofReal (p.toReal/2) := calc
      _ ≤ μ (cdfUnit μ ⁻¹' Iic t') :=
        measure_mono (preimage_mono (Iic_subset_Iic.mpr (show (t : ℝ) ≤ (t' : ℝ) by rw [ht0]; dsimp [t']; linarith)))
      _ = _ := cdfUnit_preimage_measure t' (by dsimp [t']; linarith) (by dsimp [t']; linarith)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (show 0 ≤ p.toReal/2 by linarith)] at hreal
    linarith
  · rcases lt_or_eq_of_le t.property.2 with h1|h1
    · exact cdfUnit_preimage_measure t ht h1
    · have he : cdfUnit μ ⁻¹' Iic t = univ := eq_univ_of_forall fun x => by
        change cdf μ x ≤ (t : ℝ)
        rw [h1]
        exact cdf_le_one μ x
      rw [he,measure_univ,h1,ENNReal.ofReal_one]

/-- A measurable map sends fair binary streams to Lebesgue measure on the unit interval. -/
theorem exists_fairBinaryRealMeasure_to_unitInterval :
    ∃ f : (ℕ → Bool) → I, MeasurePreserving f fairBinaryRealMeasure volume := by
  let e := embeddingReal (ℕ → Bool)
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal _
  let μ := fairBinaryRealMeasure.map e
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  haveI : NoAtoms μ := by
    constructor
    intro y
    rw [Measure.map_apply he.measurable (measurableSet_singleton y)]
    by_cases hy : y ∈ range e
    · obtain ⟨x,rfl⟩ := hy
      have heq : e ⁻¹' {e x} = {x} := by
        ext z
        simp only [mem_preimage,mem_singleton_iff,he.injective.eq_iff]
      rw [heq,measure_singleton]
    · have hEmpty : e ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => hy ⟨x,hx⟩)
      rw [hEmpty,measure_empty]
  exact ⟨cdfUnit μ ∘ e, (measurePreserving_cdfUnit μ).comp ⟨he.measurable,rfl⟩⟩

/-- A family meeting each fair binary null set in at most countably many
coordinates yields the native standard Borel fixed-marginal separation. -/
theorem borelFixedMarginalSeparation_of_binary_null_preimages {J : Type}
    (a : StandardCircle.Weights) (r : J → ℕ → Bool) (hJ : (ℵ₁ : Cardinal) < #J)
    (hr : HasCountableNullPreimages fairBinaryRealMeasure r) : BorelFixedMarginalSeparation := by
  obtain ⟨f,hf⟩ := exists_fairBinaryRealMeasure_to_unitInterval
  let g : (ℕ → Bool) → ℝ := Subtype.val ∘ f
  have hg := unitInterval.measurePreserving_coe.comp hf
  apply borelFixedMarginalSeparation_of_countable_null_preimages a (g ∘ r) hJ
  intro N hN hzero
  have hz : fairBinaryRealMeasure (g ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hg.measurable hN,hg.map_eq,Measure.restrict_apply hN]
    exact measure_mono_null inter_subset_left hzero
  exact hr _ (hN.preimage hg.measurable) hz

/-- It suffices to check countable preimages for the explicit cylinder null codes. -/
theorem borelFixedMarginalSeparation_of_binary_cover_preimages {J : Type}
    (a : StandardCircle.Weights) (r : J → ℕ → Bool) (hJ : (ℵ₁ : Cardinal) < #J)
    (hr : ∀ c, BinaryCoverValid c → (r ⁻¹' binaryCoveredSet c).Countable) : BorelFixedMarginalSeparation := by
  apply borelFixedMarginalSeparation_of_binary_null_preimages a r hJ
  intro N _ hN
  obtain ⟨c,hc,hSub⟩ := (fairBinaryRealMeasure_null_iff_exists_code N).mp hN
  exact (hr c hc).mono (preimage_mono hSub)

end
end LeanPapers.DirectSums.Risk
