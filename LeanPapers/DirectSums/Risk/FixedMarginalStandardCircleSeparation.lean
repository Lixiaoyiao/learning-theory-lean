import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleProductAdmissible
import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleIidUpper
import LeanPapers.DirectSums.Risk.StandardCircleRatio

/-! Conditional fixed-marginal separation in the completed iterated model
on the actual Haar circle, with the null-ideal gap as the hypothesis. -/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace LeanPapers.DirectSums.Risk.StandardCircle

def circleSingleDeterministicRisk (a : Weights) (T : Set G) (n : ℕ) : ℝ≥0∞ :=
  ⨅ f : {f : Records n → Input → Label // IidAdmissible a T (IidRule.deterministic f)},
    ⨆ h : Target T, iidRisk a (IidRule.deterministic f.val) h

def circleWorstProductRisk (a : Weights) {T : Set G} (e : PrefixOrder T) (r n : ℕ) : ℝ≥0∞ :=
  ⨆ h : Fin r → Target T, productIteratedRisk (n := n) a e h

/-- Under the null-ideal gap the actual completed-iterated shared-prefix
learner separates from the capped sum of single-task minimax risks. -/
theorem exists_standardCircle_deterministic_separation (a : Weights)
    (hGap : nullIdealUniformity haar < nullIdealCovering haar) :
    ∃ (T : Set G) (e : PrefixOrder T),
      (∀ n (r : ℕ) (h : Fin r → Target T), AEMeasurable (productTestError a e h)
        (productTrainLaw a r n)) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (circleWorstProductRisk a e (n+1) n).toReal /
          min 1 (((n+1 : ℕ) : ℝ)*(circleSingleDeterministicRisk a T n).toReal) < ε := by
  obtain ⟨T,e,c,_,he,hc,hSingleL⟩ := fixedMarginal_standardCircle_iid_lower a hGap
  refine ⟨T,e,fun n r h => productTestError_aemeasurable (n := n) a e he h,fun ε hε => ?_⟩
  let d : ℝ≥0∞ := min c 1
  have hd : 0 < d := lt_min hc (by simp)
  have hdFin : d ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hFin : a.w ≠ ⊤ ∧ a.p ≠ ⊤ ∧ a.v ≠ ⊤ := by
    have ht : a.w+a.p+a.v ≠ ⊤ := by rw [a.total]; simp
    simpa only [ENNReal.add_ne_top,and_assoc] using ht
  obtain ⟨hwFin,hpFin,hvFin⟩ := hFin
  have hReal : a.w.toReal+a.p.toReal+a.v.toReal = 1 := by
    rw [← ENNReal.toReal_add hwFin hpFin,← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hwFin,hpFin⟩) hvFin,
      a.total,ENNReal.toReal_one]
  have hw := ENNReal.toReal_pos a.w_pos.ne' hwFin
  have hv := ENNReal.toReal_pos a.v_pos.ne' hvFin
  have hp := ENNReal.toReal_pos a.p_pos.ne' hpFin
  have hl (n : ℕ) : d*(((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n)) ≤ circleSingleDeterministicRisk a T n := by
    apply le_iInf
    intro f
    obtain ⟨h,hh⟩ := hSingleL n (IidRule.deterministic f.val) f.property
    exact (mul_le_mul_left (min_le_left c 1) _).trans (hh.trans (le_iSup _ h))
  have hu (n : ℕ) : circleSingleDeterministicRisk a T n ≤
      ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n)+a.w^(n+1) := by
    apply iInf_le_of_le ⟨recoveryPrediction T,recoveryPrediction_admissible a n T⟩
    apply iSup_le
    intro h
    simpa only [add_comm] using recoveryPrediction_iidRisk_upper a h
  have hProd (n : ℕ) : circleWorstProductRisk a e (n+1) n ≤
      ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n)+((n+1 : ℕ) : ℝ≥0∞)*a.w^(n+1) :=
    iSup_le (fun h => productPrediction_iteratedRisk_upper a e he h)
  apply circle_ratio_eventually_lt (ENNReal.toReal_pos hd.ne' hdFin) hv hw (by linarith)
    (fun n => (circleSingleDeterministicRisk a T n).toReal) (fun n => (circleWorstProductRisk a e (n+1) n).toReal)
    _ _ _ hε
  · intro n
    have hf : circleSingleDeterministicRisk a T n ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (hu n)
      finiteness
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc] using ENNReal.toReal_mono hf (hl n)
  · intro n
    have hf : ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n)+a.w^(n+1) ≠ ⊤ := by finiteness
    have hadd := ENNReal.toReal_add (by finiteness : ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) ≠ ⊤)
      (by finiteness : a.w^(n+1) ≠ ⊤)
    simpa only [hadd,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc] using ENNReal.toReal_mono hf (hu n)
  · intro n
    have hf : ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n)+((n+1 : ℕ) : ℝ≥0∞)*a.w^(n+1) ≠ ⊤ := by finiteness
    have hadd := ENNReal.toReal_add (by finiteness : ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) ≠ ⊤)
      (by finiteness : ((n+1 : ℕ) : ℝ≥0∞)*a.w^(n+1) ≠ ⊤)
    simpa only [hadd,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc] using ENNReal.toReal_mono hf (hProd n)

end LeanPapers.DirectSums.Risk.StandardCircle
