import A4RiskSeriesNatOrder
import A4FirstOrderRationalTags
import A4FirstOrderNaturalSemiringBinder

/-! Bind the two rational carriers and the natural semiring in the
staged learning comparison. The only remaining inputs are stage data
and the margin relation. -/

open Fol Lattice A4NaturalFormula
open scoped bSet Flypitch

noncomputable section
namespace A4RiskSeries

private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def bindStagedRationalCarriers : bounded_formula L_ZFC 5 :=
  bd_ex (bd_ex
    (bd_and
      (bd_and
        (PaperFormula.instantiate rationalCarrierFormula (.cons (v 1) (.cons (v 3) (.cons (v 2) .nil))))
        (PaperFormula.instantiate positiveRationalCarrierFormula (.cons (v 0) (.cons (v 3) (.cons (v 2) .nil)))))
      (PaperFormula.instantiate stagedLearningWithNatOrder
        (.cons (v 4) (.cons (v 5) (.cons (v 6) (.cons (v 1) (.cons (v 0) .nil))))))))

/-- The free variables are the margin, single stages, and product stages.
All natural-operation, order and rational-carrier parameters are bound. -/
def stagedLearningWithArithmetic : bounded_formula L_ZFC 3 :=
  bindNaturalSemiring bindStagedRationalCarriers

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem stagedLearningWithArithmetic_realize (margin single product : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons margin (.cons single (.cons product .nil)))
      stagedLearningWithArithmetic .nil =
    boolean_realize_bounded_formula (S := V B)
      (.cons margin (.cons single (.cons product
        (.cons (modelRationalNameCarrier B) (.cons (modelPositiveRationalCarrier B) .nil)))))
      stagedLearningWithNatOrder .nil := by
  change boolean_realize_bounded_formula (S := V B) _ (bindNaturalSemiring bindStagedRationalCarriers) .nil = _
  rw [bindNaturalSemiring_realize]
  simp only [bindStagedRationalCarriers,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,
    rationalCarrierFormula_realize,positiveRationalCarrierFormula_realize,V_exists]
  apply le_antisymm
  · apply iSup_le
    intro Q
    apply iSup_le
    intro P
    let data := DVec.cons margin (.cons single (.cons product (.cons Q (.cons P .nil))))
    let canonical := DVec.cons margin (.cons single (.cons product
      (.cons (modelRationalNameCarrier B) (.cons (modelPositiveRationalCarrier B) .nil))))
    have hCongr := boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B))
      data canonical stagedLearningWithNatOrder .nil
    refine (inf_le_inf_right _ ?_).trans hCongr
    apply le_iInf
    intro j
    fin_cases j
    · exact le_top.trans bSet.bv_refl
    · exact le_top.trans bSet.bv_refl
    · exact le_top.trans bSet.bv_refl
    · exact inf_le_left
    · exact inf_le_right
  · apply le_iSup_of_le (modelRationalNameCarrier B)
    apply le_iSup_of_le (modelPositiveRationalCarrier B)
    exact le_inf (le_inf (le_top.trans bSet.bv_refl) (le_top.trans bSet.bv_refl)) le_rfl

theorem stagedLearningWithArithmetic_eq_stagedLearning (margin single product : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons margin (.cons single (.cons product .nil)))
      stagedLearningWithArithmetic .nil =
    boolean_realize_bounded_formula (S := V B)
      (.cons margin (.cons single (.cons product (.cons (A4CH.modelNatLEGraph B)
        (.cons (modelRationalNameCarrier B) (.cons (modelPositiveRationalCarrier B) .nil))))))
      stagedLearningFormula .nil :=
  (stagedLearningWithArithmetic_realize margin single product).trans
    (stagedLearningWithNatOrder_realize margin single product _ _)

#print axioms stagedLearningWithArithmetic_realize
#print axioms stagedLearningWithArithmetic_eq_stagedLearning

end A4RiskSeries
