import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-! The outer-measure obstruction used in the standard-Borel
fixed-marginal example of Appendix A.4. -/

namespace LeanPapers.DirectSums.Risk

open Filter MeasureTheory Set
open scoped ENNReal

private theorem eventually_small_of_geometric_lintegral_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεtop : ε ≠ ∞)
    (f : ℕ → X → ℝ≥0∞) (hf : ∀ n, AEMeasurable (f n) μ)
    (h : ∀ n, (∫⁻ x, f n x ∂μ) ≤ (1/2 : ℝ≥0∞)^n * ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x < ε := by
  have hBad (n : ℕ) : μ {x | ε ≤ f n x} ≤ (1/2 : ℝ≥0∞)^n := by
    calc
      _ ≤ (∫⁻ x, f n x ∂μ) / ε := meas_ge_le_lintegral_div (hf n) hε.ne' hεtop
      _ ≤ ((1/2 : ℝ≥0∞)^n * ε) / ε := ENNReal.div_le_div_right (h n) _
      _ = _ := ENNReal.mul_div_cancel_right hε.ne' hεtop
  have hSummable : (∑' n, μ {x | ε ≤ f n x}) ≠ ∞ := by
    have hb := ENNReal.tsum_le_tsum hBad
    have ht : (∑' n, (1/2 : ℝ≥0∞)^n) = 2 := by
      simpa only [one_div] using ENNReal.tsum_geometric_two
    rw [ht] at hb
    exact ne_top_of_le_ne_top (by norm_num) hb
  have he := ae_eventually_notMem hSummable
  filter_upwards [he] with x hx
  exact hx.mono (fun n hn => lt_of_not_ge hn)

/-- If all families of null sets indexed by the positive-outer-measure
set (T) fail to cover the shift space, the two conditional losses
cannot both have arbitrarily small worst-target expectations. No
measurability of (T) or joint measurability of the loss arrays is
required. The no-cover premise is the application of
(mathrm{non}(mathcal N)<mathrm{cov}(mathcal N)) in the paper. -/
theorem fixedMarginal_positive_conditional_risk_of_null_cover
    {X R : Type*} [MeasurableSpace X] (μ : Measure X) {T : Set X} (hT : μ T ≠ 0)
    (hCover : ∀ N : T → Set X, (∀ t, μ (N t) = 0) → ∃ s, ∀ t, s ∉ N t)
    {d : ℝ≥0∞} (hd : 0 < d) (hdtop : d ≠ ∞)
    (constantLoss : R → T → X → ℝ≥0∞) (translationLoss : R → X → X → ℝ≥0∞)
    (hConst : ∀ r t, AEMeasurable (constantLoss r t) μ)
    (hTrans : ∀ r s, AEMeasurable (translationLoss r s) μ)
    (hPair : ∀ r (t : T) s, d ≤ constantLoss r t s + translationLoss r s t.val) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ r,
      (∃ t, c ≤ ∫⁻ s, constantLoss r t s ∂μ) ∨
      (∃ s, c ≤ ∫⁻ t, translationLoss r s t ∂μ) := by
  classical
  by_contra hNone
  let ε : ℝ≥0∞ := d/2
  have hε : 0 < ε := ENNReal.div_pos hd.ne' (by norm_num)
  have hεtop : ε ≠ ∞ := ENNReal.div_ne_top hdtop (by norm_num)
  have hChoose (n : ℕ) : ∃ r, (∀ t, (∫⁻ s, constantLoss r t s ∂μ) < (1/2)^n*ε) ∧
      (∀ s, (∫⁻ t, translationLoss r s t ∂μ) < (1/2)^n*ε) := by
    by_contra hNoneAt
    apply hNone
    refine ⟨(1/2)^n*ε,ENNReal.mul_pos (pow_ne_zero _ (by simp)) hε.ne',fun r => ?_⟩
    by_contra! hr
    exact hNoneAt ⟨r,hr⟩
  choose rule hSeq using hChoose
  have hLeft (t : T) : ∀ᵐ s ∂μ, ∀ᶠ n in atTop, constantLoss (rule n) t s < ε :=
    eventually_small_of_geometric_lintegral_bound μ hε hεtop
      (fun n => constantLoss (rule n) t) (fun n => hConst (rule n) t)
      (fun n => (hSeq n).1 t |>.le)
  have hRight (s : X) : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, translationLoss (rule n) s z < ε :=
    eventually_small_of_geometric_lintegral_bound μ hε hεtop
      (fun n => translationLoss (rule n) s) (fun n => hTrans (rule n) s)
      (fun n => (hSeq n).2 s |>.le)
  obtain ⟨s,hs⟩ := hCover (fun t => {s | ¬(∀ᶠ n in atTop, constantLoss (rule n) t s < ε)})
    (fun t => ae_iff.mp (hLeft t))
  let N := {z | ¬(∀ᶠ n in atTop, translationLoss (rule n) s z < ε)}
  have hZero : μ N = 0 := ae_iff.mp (hRight s)
  apply hT (measure_mono_null _ hZero)
  intro z hz
  by_contra hAt
  let t : T := ⟨z,hz⟩
  have hf := not_not.mp (hs t)
  have hg : ∀ᶠ n in atTop, translationLoss (rule n) s z < ε := not_not.mp hAt
  obtain ⟨n,hn,hn'⟩ := (hf.and hg).exists
  have hLt := ENNReal.add_lt_add hn hn'
  change constantLoss (rule n) t s + translationLoss (rule n) s t.val < ε+ε at hLt
  rw [show ε+ε = d from ENNReal.add_halves d] at hLt
  exact (not_lt_of_ge (hPair (rule n) t s)) hLt

/-- The least cardinality of a set with positive outer measure. -/
noncomputable def nullIdealUniformity {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Cardinal := sInf {c | ∃ T : Set X, Cardinal.mk T = c ∧ μ T ≠ 0}

/-- The least cardinality of a family of null sets covering the space. -/
noncomputable def nullIdealCovering {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Cardinal := sInf {c | ∃ C : Set (Set X), Cardinal.mk C = c ∧
      (∀ s ∈ C, μ s = 0) ∧ ⋃₀ C = univ}

/-- A strict gap between the uniformity and covering numbers gives an
actual positive-outer-measure set whose indexed null families fail to
cover. -/
theorem exists_positive_set_of_nullIdeal_cardinal_gap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hμ : μ univ ≠ 0)
    (hGap : nullIdealUniformity μ < nullIdealCovering μ) :
    ∃ T : Set X, μ T ≠ 0 ∧ Cardinal.mk T = nullIdealUniformity μ ∧
      ∀ N : T → Set X, (∀ t, μ (N t) = 0) → ∃ s, ∀ t, s ∉ N t := by
  classical
  let H : Set Cardinal := {c | ∃ T : Set X, Cardinal.mk T = c ∧ μ T ≠ 0}
  have hH : H.Nonempty := ⟨Cardinal.mk (univ : Set X),univ,rfl,hμ⟩
  have hMin : nullIdealUniformity μ ∈ H := csInf_mem hH
  obtain ⟨T,hTcard,hT⟩ := hMin
  refine ⟨T,hT,hTcard,fun N hN => ?_⟩
  by_contra! hAll
  have hUnion : ⋃₀ Set.range N = univ := by
    apply Set.eq_univ_of_forall
    intro s
    obtain ⟨t,ht⟩ := hAll s
    exact mem_sUnion.mpr ⟨N t,mem_range_self t,ht⟩
  have hCov : nullIdealCovering μ ≤ Cardinal.mk (Set.range N) := by
    apply csInf_le (OrderBot.bddBelow _)
    exact ⟨Set.range N,rfl,(by rintro _ ⟨t,rfl⟩; exact hN t),hUnion⟩
  exact hGap.not_ge (hCov.trans (Cardinal.mk_range_le.trans_eq hTcard))


end LeanPapers.DirectSums.Risk
