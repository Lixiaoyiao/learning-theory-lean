import A4RandomGridComparisonBridge
import A4RandomGridWeightedBridge
import A4NamedCircleProductProbabilityData
import A4RiskStageArithmetic

/-! The single and product marked-circle risk names satisfy the same
arithmetic validator as the canonical atomic grid. Replacing those
fields preserves the exact first-order risk formulas. -/

open Fol Lattice A4SectionRisk A4BooleanReal A4NaturalFormula A4CH
open LeanPapers.DirectSums.Risk
open scoped bSet Flypitch

noncomputable section
namespace A4RiskSeries

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The original stage data with the canonical arithmetic names. -/
def canonicalRiskArithmeticNames (d : ModelRiskCutNames B) : ModelRiskCutNames B :=
  atomicGridNames {d with realRatLess := modelRealRationalLessGraph B}

set_option maxHeartbeats 950000 in
theorem canonicalRiskArithmeticNames_arguments (d : ModelRiskCutNames B)
    (h : (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B) (stageFields d) riskStageArithmeticFormula DVec.nil)
    (q : bSet B) (i : Fin 24) :
    (⊤ : B) ≤ (d.arguments q).nth' i =ᴮ ((canonicalRiskArithmeticNames d).arguments q).nth' i := by
  let ref : ModelRiskCutNames B := {d with realRatLess := modelRealRationalLessGraph B}
  have hr : ref.realRatLess = modelRealRationalLessGraph B := rfl
  have hFields := (riskStageArithmeticFormula_iff_atomicGridNames ref hr (stageFields d)).mp h
  fin_cases i
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact hFields 11 (by decide)
  · exact hFields 12 (by decide)
  · exact hFields 13 (by decide)
  · exact bSet.bv_refl
  · exact hFields 15 (by decide)
  · exact hFields 16 (by decide)
  · exact hFields 17 (by decide)
  · exact hFields 18 (by decide)
  · exact hFields 19 (by decide)
  · exact hFields 20 (by decide)
  · exact hFields 21 (by decide)
  · exact hFields 22 (by decide)
  · exact bSet.bv_refl

theorem riskFormula_canonicalArithmetic (d : ModelRiskCutNames B)
    (h : (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B) (stageFields d) riskStageArithmeticFormula DVec.nil)
    (q : bSet B) (formula : bounded_formula L_ZFC 24) :
    boolean_realize_bounded_formula (S := V B) (d.arguments q) formula DVec.nil =
      boolean_realize_bounded_formula (S := V B) ((canonicalRiskArithmeticNames d).arguments q) formula DVec.nil := by
  let x := d.arguments q
  let y := (canonicalRiskArithmeticNames d).arguments q
  have hx : (⊤ : B) ≤ ⨅ i : Fin 24, (V B).eq (x.nth' i) (y.nth' i) :=
    le_iInf (canonicalRiskArithmeticNames_arguments d h q)
  have hy : (⊤ : B) ≤ ⨅ i : Fin 24, (V B).eq (y.nth' i) (x.nth' i) :=
    le_iInf fun i => bSet.bv_symm (canonicalRiskArithmeticNames_arguments d h q i)
  apply le_antisymm
  · exact (le_inf (le_top.trans hx) le_rfl).trans
      (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) x y formula DVec.nil)
  · exact (le_inf (le_top.trans hy) le_rfl).trans
      (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) y x formula DVec.nil)

theorem riskUpperValue_canonicalArithmetic (d : ModelRiskCutNames B)
    (h : (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B) (stageFields d) riskStageArithmeticFormula DVec.nil)
    (q : bSet B) :
    riskUpperValue d q = riskUpperValue (canonicalRiskArithmeticNames d) q := by
  rw [← riskUpperFormula_realize d q,← riskUpperFormula_realize (canonicalRiskArithmeticNames d) q]
  exact riskFormula_canonicalArithmetic d h q riskUpperFormula

theorem riskLowerValue_canonicalArithmetic (d : ModelRiskCutNames B)
    (h : (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B) (stageFields d) riskStageArithmeticFormula DVec.nil)
    (q : bSet B) :
    riskLowerValue d q = riskLowerValue (canonicalRiskArithmeticNames d) q := by
  rw [← riskLowerFormula_realize d q,← riskLowerFormula_realize (canonicalRiskArithmeticNames d) q]
  exact riskFormula_canonicalArithmetic d h q riskLowerFormula

end A4RiskSeries

namespace A4MarkedCircle

open A4RiskSeries A4RationalCovers A4Probability A4GridNaturalGraphs

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem realZero_checked (I : Type) :
    (⊤ : Algebra I) ≤ realZero I =ᴮ checkedCut 0 := by
  simpa only [realZero,Rat.cast_zero] using (measurableRationalCut_const_rat (I := I) 0)

set_option maxHeartbeats 950000 in
theorem markedCircleRiskNames_satisfies_arithmetic {I : Type} (T : Name I) (n : ℕ) :
    (⊤ : Algebra I) ≤ boolean_realize_bounded_formula (S := V (Algebra I))
      (stageFields (markedCircleRiskNames T n)) riskStageArithmeticFormula DVec.nil := by
  rw [riskStageArithmeticFormula_realize]
  unfold riskStageArithmeticValue
  apply le_iInf
  intro i
  apply le_iInf
  intro hi
  have hR := dedekindCutSpace_eq_roundedCutCarrier I
  rcases (mem_arithmeticFields i).mp hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bSet.bv_refl
  · exact hR
  · exact realRatLessGraph_eq_canonical hR
  · exact floorGraph_eq_canonical hR
  · exact bSet.bv_refl
  · exact atomicGridNames_succ_eq (markedCircleRiskNames T n)
  · exact gridWeightedAdditionGraph_eq_canonical I
  · exact bSet.bv_refl
  · exact realZero_checked I
  · exact bSet.bv_refl
  · exact gridLessGraph_eq_canonical hR

theorem markedCircleProductRiskNames_satisfies_arithmetic {I : Type} (T : Name I) (r n : ℕ) :
    (⊤ : Algebra I) ≤ boolean_realize_bounded_formula (S := V (Algebra I))
      (stageFields (markedCircleProductRiskNames T r n)) riskStageArithmeticFormula DVec.nil := by
  have h := markedCircleRiskNames_satisfies_arithmetic T n
  rw [riskStageArithmeticFormula_realize] at h ⊢
  unfold riskStageArithmeticValue at h ⊢
  apply le_iInf
  intro i
  apply le_iInf
  intro hi
  have he : (stageFields (markedCircleProductRiskNames T r n)).nth' i =
      (stageFields (markedCircleRiskNames T n)).nth' i := by
    rcases (mem_arithmeticFields i).mp hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [he]
  exact (h.trans (iInf_le _ i)).trans (iInf_le _ hi)

/-- The marked-circle marginal lower cut with the canonical arithmetic. -/
theorem markedCircleRiskLower_canonicalArithmetic {I : Type} (T : Name I) (n : ℕ) (q : Name I) :
    riskLowerValue (markedCircleRiskNames T n) q =
      riskLowerValue (canonicalRiskArithmeticNames (markedCircleRiskNames T n)) q :=
  riskLowerValue_canonicalArithmetic _ (markedCircleRiskNames_satisfies_arithmetic T n) q

/-- The marked-circle product upper cut with the canonical arithmetic. -/
theorem markedCircleProductRiskUpper_canonicalArithmetic {I : Type} (T : Name I) (r n : ℕ) (q : Name I) :
    riskUpperValue (markedCircleProductRiskNames T r n) q =
      riskUpperValue (canonicalRiskArithmeticNames (markedCircleProductRiskNames T r n)) q :=
  riskUpperValue_canonicalArithmetic _ (markedCircleProductRiskNames_satisfies_arithmetic T r n) q

#print axioms markedCircleRiskNames_satisfies_arithmetic
#print axioms markedCircleProductRiskNames_satisfies_arithmetic
#print axioms markedCircleRiskLower_canonicalArithmetic
#print axioms markedCircleProductRiskUpper_canonicalArithmetic

end A4MarkedCircle
