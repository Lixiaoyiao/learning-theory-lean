import A4RiskSeriesFormula
import A4NamedCircleRandomSeparation

/-! The genuine random marked-circle experiments satisfy the staged
first-order learning formula whose cuts are evaluated from risk data. -/

open Fol Lattice A4SectionRisk A4LearningCuts A4RationalCovers
open LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Cardinal Classical

noncomputable section

namespace A4RiskSeries

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- A fixed named experiment at each checked sampling stage. -/
def fixedRiskStageTable (data : ℕ → ModelRiskCutNames B) : bSet B :=
  stageTable (I := PUnit) (fun n _ => data n) (fun _ _ => ⊤)

theorem stageValue_fixedRiskStageTable (k : Kind) (data : ℕ → ModelRiskCutNames B)
    (n : ℕ) (q : bSet B) :
    stageValue k q (bSet.of_nat n) (fixedRiskStageTable data) = k.value (data n) q := by
  rw [fixedRiskStageTable,stageValue_stageTable]
  simp

/-- The original exact risk parameter comparison agrees with the
comparison that reads its cuts from the supplied stage risk data. -/
theorem stagedLearningFormula_eq_sectionLearningFormula {I : Type}
    (product single : ℕ → RiskCutNames I) (r : ℕ → ℕ) :
    let d := sectionLearningRelations product single r
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
      (.cons d.margin (.cons (fixedRiskStageTable single) (.cons (fixedRiskStageTable product)
        (.cons d.order (.cons d.rationals (.cons d.positiveRationals .nil)))))) stagedLearningFormula .nil =
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
      (.cons d.margin (.cons d.lower (.cons d.upper (.cons d.order
        (.cons d.rationals (.cons d.positiveRationals .nil)))))) learningCutFormula .nil := by
  dsimp only
  apply stagedLearningFormula_eq_learningCutFormula (sectionLearningRelations product single r) rfl
    (fixedRiskStageTable product) (fixedRiskStageTable single)
  · intro n q
    rw [stageValue_fixedRiskStageTable]
    exact (sectionLearningRelations_upper product single r n q).symm
  · intro n q
    rw [stageValue_fixedRiskStageTable]
    exact (sectionLearningRelations_lower product single r n q).symm

end A4RiskSeries

namespace A4MarkedCircle

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra Coordinates

/-- In the random real model, the actual marked-circle single-task and
IID product experiments force the staged asymptotic risk separation. -/
theorem randomModel_markedCircle_staged_asymptotic :
    let product (n : ℕ) : RiskCutNames Coordinates :=
      markedCircleProductRiskNames smallLebesgueCutFamily (n+1) (n+1)
    let single (n : ℕ) : RiskCutNames Coordinates :=
      markedCircleRiskNames smallLebesgueCutFamily (n+1)
    let d := sectionLearningRelations product single (fun n => n+1)
    (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B)
      (.cons d.margin (.cons (A4RiskSeries.fixedRiskStageTable single)
        (.cons (A4RiskSeries.fixedRiskStageTable product) (.cons d.order
          (.cons d.rationals (.cons d.positiveRationals .nil)))))) A4RiskSeries.stagedLearningFormula .nil := by
  dsimp only
  rw [A4RiskSeries.stagedLearningFormula_eq_sectionLearningFormula]
  exact randomModel_markedCircle_asymptotic

#print axioms A4RiskSeries.stagedLearningFormula_eq_sectionLearningFormula
#print axioms randomModel_markedCircle_staged_asymptotic

end A4MarkedCircle
