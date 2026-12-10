import A4FirstOrderNaturalArithmetic
import A4RiskSeriesFormula
import A4SectionLearningAssembly

/-! Recover the order argument of the staged learning comparison from
the first-order definition of the order on the finite ordinals. -/

open Fol Lattice A4NaturalFormula A4LearningCuts A4SectionRisk
open LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4RiskSeries

private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def orderFirstStaged := PaperFormula.instantiate stagedLearningFormula
  (.cons (v (n := 6) 1) (.cons (v 2) (.cons (v 3) (.cons (v 0) (.cons (v 4) (.cons (v 5) .nil))))))

/-- The arguments are the margin, single and product stage graphs, the
rationals, and the positive rationals. The finite ordinal order is bound. -/
def stagedLearningWithNatOrder : bounded_formula L_ZFC 5 :=
  bd_ex (bd_and
    (PaperFormula.instantiate natLEGraphFormula (.cons (v 0) .nil)) orderFirstStaged)

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem realize_orderFirstStaged (order margin single product rationals positive : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons order (.cons margin (.cons single (.cons product (.cons rationals (.cons positive .nil))))))
      orderFirstStaged .nil =
    boolean_realize_bounded_formula (S := V B)
      (.cons margin (.cons single (.cons product (.cons order (.cons rationals (.cons positive .nil))))))
      stagedLearningFormula .nil := by
  simp only [orderFirstStaged,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth]

theorem stagedLearningWithNatOrder_realize (margin single product rationals positive : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons margin (.cons single (.cons product (.cons rationals (.cons positive .nil)))))
      stagedLearningWithNatOrder .nil =
    boolean_realize_bounded_formula (S := V B)
      (.cons margin (.cons single (.cons product
        (.cons (A4CH.modelNatLEGraph B) (.cons rationals (.cons positive .nil))))))
      stagedLearningFormula .nil := by
  let rest := DVec.cons margin (.cons single (.cons product (.cons rationals (.cons positive .nil))))
  let P (order : bSet B) := boolean_realize_bounded_formula (S := V B)
    (.cons order rest) orderFirstStaged .nil
  have he : bSet.B_ext P := B_ext_left_realize_bounded_formula orderFirstStaged rest
  rw [← realize_orderFirstStaged]
  simp only [stagedLearningWithNatOrder,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,DVec.nth,natLEGraphFormula_realize,V_exists]
  exact le_antisymm (iSup_le fun order => he order (A4CH.modelNatLEGraph B))
    (le_iSup_of_le (A4CH.modelNatLEGraph B) (le_inf bSet.bv_refl le_rfl))

theorem booleanModelCutRelations_order (upper lower : ℕ → ℚ → B) (r : ℕ → ℕ) :
    (booleanModelCutRelations upper lower r).order = A4CH.modelNatLEGraph B := rfl

theorem booleanNamedRepeatCutRelations_order (upper lower : ℕ → ℚ → B) (r : bSet B) :
    (booleanNamedRepeatCutRelations upper lower r).order = A4CH.modelNatLEGraph B := rfl

theorem sectionLearningRelations_order {I : Type} (product single : ℕ → RiskCutNames I) (r : ℕ → ℕ) :
    (sectionLearningRelations product single r).order = A4CH.modelNatLEGraph _ := rfl

#print axioms stagedLearningWithNatOrder_realize
#print axioms booleanNamedRepeatCutRelations_order
#print axioms sectionLearningRelations_order
end A4RiskSeries
