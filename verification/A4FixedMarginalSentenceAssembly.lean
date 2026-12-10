import A4StagedLearningArithmeticModels

/-! Quantifier assembly for the fixed-marginal separation statement.
The supplied first-order stage predicate must certify the stage graphs
and canonical arithmetic of the probability and risk calculations. -/

open Fol Lattice A4RiskSeries
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private someFields realize_someFields from A4RiskSeriesFormula

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def separatedStages : F 19 :=
  PaperFormula.instantiate stagedLearningWithRepeat (.cons (v 10) (.cons (v 17) (.cons (v 18) .nil)))

/-- Quantify the seventeen fixed-marginal parameters, then the two stage
tables. The stage predicate is a syntactic argument and uses that same
variable order. -/
def fixedMarginalSeparationSentence (validStages : F 19) : sentence L_ZFC :=
  someFields 19 (bd_and (bd_and (fixedMarginalExperimentFormula.cast (by decide)) validStages) separatedStages)

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def fixedMarginalBaseValue (data : DVec (bSet B) 19) : B :=
  boolean_realize_bounded_formula (S := V B) (data.trunc 17 (by decide))
    fixedMarginalExperimentFormula .nil

def separatedStagesValue (data : DVec (bSet B) 19) : B :=
  boolean_realize_bounded_formula (S := V B) (.cons (data.nth' 10) (.cons (data.nth' 17) (.cons (data.nth' 18) .nil)))
    stagedLearningWithRepeat .nil

theorem fixedMarginalSeparationSentence_realize (validStages : F 19) :
    boolean_realize_sentence (V B) (fixedMarginalSeparationSentence validStages) =
      ⨆ data : DVec (bSet B) 19, (fixedMarginalBaseValue data ⊓
        boolean_realize_bounded_formula (S := V B) data validStages .nil) ⊓ separatedStagesValue data := by
  change boolean_realize_bounded_formula (S := V B) .nil
    (someFields 19 (bd_and (bd_and (fixedMarginalExperimentFormula.cast (by decide)) validStages) separatedStages))
    .nil = _
  rw [realize_someFields]
  apply iSup_congr
  intro data
  have hNil : data.append (.nil : DVec (bSet B) 0) = data := DVec.cast_append_nil data rfl
  let body : F 19 := bd_and (bd_and (fixedMarginalExperimentFormula.cast (by decide)) validStages) separatedStages
  refine (congrArg (fun xs : DVec (bSet B) 19 => boolean_realize_bounded_formula (S := V B) xs body .nil)
    hNil).trans ?_
  simp only [fixedMarginalBaseValue,separatedStagesValue,boolean_realize_bounded_formula_and,
    body,boolean_realize_cast_bounded_formula,separatedStages,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term]
  rfl

theorem fixedMarginalSeparationSentence_true_of_witness {G : B} (validStages : F 19)
    (data : DVec (bSet B) 19) (hBase : G ≤ fixedMarginalBaseValue data)
    (hStages : G ≤ boolean_realize_bounded_formula (S := V B) data validStages .nil)
    (hGap : G ≤ separatedStagesValue data) :
    G ≤ boolean_realize_sentence (V B) (fixedMarginalSeparationSentence validStages) := by
  rw [fixedMarginalSeparationSentence_realize]
  exact le_iSup_of_le data (le_inf (le_inf hBase hStages) hGap)

theorem fixedMarginalSeparationSentence_false_of_valid_cases {G : B} (validStages : F 19)
    (h : ∀ data : DVec (bSet B) 19, G ⊓
      (fixedMarginalBaseValue data ⊓ boolean_realize_bounded_formula (S := V B) data validStages .nil) ≤
        (separatedStagesValue data)ᶜ) :
    G ≤ (boolean_realize_sentence (V B) (fixedMarginalSeparationSentence validStages))ᶜ := by
  rw [fixedMarginalSeparationSentence_realize,compl_iSup]
  apply le_iInf
  intro data
  rw [compl_inf]
  exact _root_.deduction.mp (h data)

#print axioms fixedMarginalSeparationSentence_realize
#print axioms fixedMarginalSeparationSentence_true_of_witness
#print axioms fixedMarginalSeparationSentence_false_of_valid_cases

end A4CH
