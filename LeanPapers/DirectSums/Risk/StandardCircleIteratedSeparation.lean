import LeanPapers.DirectSums.Risk.StandardCircleProductIteratedBridge

/-! The conditional circle separation in the deterministic iterated model
of the positive CH theorem. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Filter
open scoped ENNReal
noncomputable section

/-- Under the null-ideal gap, the ratio of the product risk to the capped
sum of marginal risks tends to zero in the same test-first minimax model. -/
theorem exists_standardCircle_iterated_deterministic_separation (a : Weights)
    (hGap : nullIdealUniformity haar < nullIdealCovering haar) :
    ∃ T : Set G, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      circleProductIteratedRisk a T (n+1) n /
        min 1 (((n+1 : ℕ):ℝ)*circleSingleIteratedRisk a T n) < ε := by
  obtain ⟨T,e,c,_,he,hc,hc₁,hLower⟩ := circleSingleIteratedRisk_lower a hGap
  refine ⟨T,fun ε hε => ?_⟩
  have hFin : a.w ≠ ⊤ ∧ a.p ≠ ⊤ ∧ a.v ≠ ⊤ := by
    have ht : a.w+a.p+a.v ≠ ⊤ := by rw [a.total]; simp
    simpa only [ENNReal.add_ne_top,and_assoc] using ht
  obtain ⟨hwFin,hpFin,hvFin⟩ := hFin
  have hReal : a.w.toReal+a.p.toReal+a.v.toReal = 1 := by
    rw [← ENNReal.toReal_add hwFin hpFin,← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hwFin,hpFin⟩)
      hvFin,a.total,ENNReal.toReal_one]
  have hw := ENNReal.toReal_pos a.w_pos.ne' hwFin
  have hv := ENNReal.toReal_pos a.v_pos.ne' hvFin
  have hp := ENNReal.toReal_pos a.p_pos.ne' hpFin
  have hcFin := ne_top_of_le_ne_top ENNReal.one_ne_top hc₁
  have hcReal := ENNReal.toReal_pos hc.ne' hcFin
  have hcLe : c.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hc₁
  let L (n : ℕ) := c.toReal*(((n+1 : ℕ):ℝ)*a.v.toReal*a.w.toReal^n)
  let P (n : ℕ) := circleProductIteratedRisk a T (n+1) n
  have hSingle (n : ℕ) : L n ≤ circleSingleIteratedRisk a T n := by
    simpa only [L,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc] using hLower n
  have hProduct (n : ℕ) :
      P n ≤ ((n+1 : ℕ):ℝ)*a.v.toReal*a.w.toReal^n+((n+1 : ℕ):ℝ)*a.w.toReal^(n+1) := by
    have hf : ((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n)+((n+1 : ℕ):ℝ≥0∞)*a.w^(n+1) ≠ ⊤ := by finiteness
    have ha := ENNReal.toReal_add (by finiteness : ((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n) ≠ ⊤)
      (by finiteness : ((n+1 : ℕ):ℝ≥0∞)*a.w^(n+1) ≠ ⊤)
    simpa only [P,ha,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc] using
      circleProductIteratedRisk_upper (n := n) (r := n+1) a e he
  have hAux (n : ℕ) : L n ≤ ((n+1 : ℕ):ℝ)*a.v.toReal*a.w.toReal^n+a.w.toReal^(n+1) := by
    exact (mul_le_of_le_one_left (by positivity) hcLe).trans (le_add_of_nonneg_right (by positivity))
  have hLimit := circle_ratio_eventually_lt hcReal hv hw (by linarith) L P
    (fun _ => le_rfl) hAux hProduct hε
  filter_upwards [hLimit] with n hn
  have hSmall : 0 < min 1 (((n+1 : ℕ):ℝ)*L n) := lt_min zero_lt_one (by
    unfold L
    positivity)
  have hDen : min 1 (((n+1 : ℕ):ℝ)*L n) ≤
      min 1 (((n+1 : ℕ):ℝ)*circleSingleIteratedRisk a T n) :=
    min_le_min_left 1 (mul_le_mul_of_nonneg_left (hSingle n) (by positivity))
  change P n / min 1 (((n+1 : ℕ):ℝ)*circleSingleIteratedRisk a T n) < ε
  by_cases hP : 0 ≤ P n
  · exact (div_le_div_of_nonneg_left hP hSmall hDen).trans_lt hn
  · exact (div_neg_of_neg_of_pos (lt_of_not_ge hP) (hSmall.trans_le hDen)).trans hε

end
end LeanPapers.DirectSums.Risk.StandardCircle
