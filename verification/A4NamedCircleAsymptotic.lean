import A4NamedCircleRiskData
import A4SectionLearningAssembly
import LeanPapers.DirectSums.Risk.StandardCircleRatio

/-! The rational-risk bounds for the actual circle law imply the internal
asymptotic comparison with `n+1` tasks. -/

open Fol Filter Lattice A4LearningCuts A4SectionRisk
open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- Mass of exactly one ordinary circle observation in `n+1` draws. -/
def isolatedCircleMass (n : ℕ) : ℚ := (n+1 : ℕ) * (1/4) * (1/2)^n

/-- The shared-prefix upper bound with `n+1` tasks. -/
def prefixProductMassBound (n : ℕ) : ℚ := isolatedCircleMass n + (n+1 : ℕ) * (1/2)^(n+1)

private theorem circleCuts_eventually_fit (η : ℚ) (hη : 0 < η) (hη₁ : η ≤ 1) (e : ℚ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      2 * prefixProductMassBound n < e * min 1 ((n+1 : ℕ) * ((η/2) * isolatedCircleMass n)) := by
  have hC : (0 : ℝ) < ((η/2 : ℚ) : ℝ) := by exact_mod_cast (show 0 < η/2 by positivity)
  have hC₁ : ((η/2 : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast (show η/2 ≤ 1 by linarith)
  have hE : (0 : ℝ) < ((e/2 : ℚ) : ℝ) := by exact_mod_cast (show 0 < e/2 by positivity)
  let L (n : ℕ) : ℝ := ((η/2 : ℚ) : ℝ) * ((n+1 : ℕ) * (1/4) * (1/2)^n)
  let P (n : ℕ) : ℝ := (n+1 : ℕ) * (1/4) * (1/2)^n + (n+1 : ℕ) * (1/2)^(n+1)
  have hCmp := circle_ratio_eventually_lt (c := ((η/2 : ℚ) : ℝ)) (v := (1/4 : ℝ)) (w := (1/2 : ℝ))
    hC (by norm_num) (by norm_num) (by norm_num) L P (fun _ => le_rfl)
    (fun _ => (mul_le_of_le_one_left (by positivity) hC₁).trans (le_add_of_nonneg_right (by positivity)))
    (fun _ => le_rfl) hE
  filter_upwards [hCmp] with n hn
  have hPos : 0 < min (1 : ℝ) ((n+1 : ℕ) * L n) := lt_min zero_lt_one (by dsimp [L]; positivity)
  have hh := (div_lt_iff₀ hPos).mp hn
  have hh' : 2 * P n < (e : ℝ) * min 1 ((n+1 : ℕ) * L n) := by
    push_cast at hh ⊢
    linarith only [hh]
  apply (Rat.cast_lt (K := ℝ)).mp
  dsimp only [P,L] at hh'
  unfold prefixProductMassBound isolatedCircleMass
  push_cast [Rat.cast_min] at hh' ⊢
  exact hh'

/-- The original learning comparison follows from the two risk bounds on
the actual marginal data and the chosen product data. The bounds can be
verified locally under the same Boolean condition. -/
theorem markedCircle_asymptotic_of_riskBounds {I : Type} (T : Name I) (product : ℕ → RiskCutNames I)
    (η : ℚ) (hη : 0 < η) (hη₁ : η ≤ 1) {Γ : B I}
    (hSingle : ∀ n, Γ ≤ riskLowerValue (markedCircleRiskNames T (n+1))
      (rationalNameTag ((η/2) * isolatedCircleMass n)))
    (hProduct : ∀ n, Γ ≤ riskUpperValue (product n) (rationalNameTag (2 * prefixProductMassBound n))) :
    let d := sectionLearningRelations product (fun n => markedCircleRiskNames T (n+1)) (fun n => n+1)
    Γ ≤ boolean_realize_bounded_formula (S := V (B I))
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil := by
  dsimp only
  rw [sectionLearningFormula_realize]
  apply le_iInf
  intro e
  obtain ⟨m,hm⟩ := eventually_atTop.mp (circleCuts_eventually_fit η hη hη₁ e.val e.property)
  apply le_iSup_of_le m
  apply le_iInf
  intro n
  by_cases h : m ≤ n
  · rw [if_pos h,top_imp]
    apply le_iSup_of_le (2 * prefixProductMassBound n)
    apply le_iSup_of_le ((η/2) * isolatedCircleMass n)
    rw [if_pos (hm n h),inf_top_eq]
    exact le_inf (hProduct n) (hSingle n)
  · simp [h,_root_.imp]

#print axioms markedCircle_asymptotic_of_riskBounds

end A4MarkedCircle
