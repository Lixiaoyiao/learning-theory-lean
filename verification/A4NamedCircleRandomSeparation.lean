import A4NamedCircleUniformLower
import A4NamedCircleProductRiskUpper

/-! The random real model forces the asymptotic risk separation for the
same marked-circle marginal and its actual IID product experiments. -/

open Fol A4LearningCuts A4SectionRisk A4RationalCovers LeanPapers.DirectSums.Risk
open scoped Flypitch Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra Coordinates

private def circleProductData (n : ℕ) : RiskCutNames Coordinates :=
  markedCircleProductRiskNames smallLebesgueCutFamily (n+1) (n+1)

set_option maxHeartbeats 1600000 in
/-- The actual single-task and product laws in the random real model
satisfy the first-order asymptotic risk comparison with Boolean value one. -/
theorem randomModel_markedCircle_asymptotic :
    let d := sectionLearningRelations circleProductData
      (fun n => markedCircleRiskNames smallLebesgueCutFamily (n+1)) (fun n => n+1)
    (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B)
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil :=
  randomModel_markedCircle_asymptotic_of_product (Γ := (⊤ : B)) circleProductData markedCirclePrefixLearner_productRisk_upper

#print axioms randomModel_markedCircle_asymptotic

end A4MarkedCircle
