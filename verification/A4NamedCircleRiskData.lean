import A4ActualSuccessSections
import A4NamedCircleSuccess
import A4NamedCircleProbabilityIID
import A4GridNaturalGraphs
import A4GridWeightedAddition
import A4SectionRiskCuts

/-! All data ports of the single-task risk formulas for the actual marked-circle model. -/

open Fol Lattice
open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk
open A4GridNaturalGraphs
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- No precomputed risk values are inputs. The formula gets the real
experiment's training and test laws and its deterministic data maps. -/
def markedCircleRiskNames {I : Type} (T : Name I) (n : ℕ) : RiskCutNames I where
  obsGraph := markedCircleObservationGraph T n
  labelGraph := markedCircleLabelGraph T (markedCircleIIDCarrier I n)
  obsCarrier := circleTupleCarrier (markedCircleLabelCarrier I) n
  labelCarrier := markedCircleLabelCarrier I
  targets := markedCircleTargetCarrier T
  training := markedCircleIIDCarrier I n
  testing := markedCircleInputCarrier I
  trainNull := markedCircleIIDNullFamily I n
  testComplete := markedCircleCompletedFamily I
  trainComplete := markedCircleIIDCompletedFamily I n
  testMeasure := markedCircleCompletedProbabilityGraph I
  rationals := rationalNameCarrier I
  reals := dedekindCutSpace I
  realRatLess := realRatLessGraph I
  trainMeasure := markedCircleIIDProbabilityGraph I n
  floor := floorGraph I
  natOrder := natOrderGraph I
  succ := natSuccessorGraph I
  addWeight := gridWeightedAdditionGraph I
  natZero := natZero I
  realZero := realZero I
  ratLess := ratLessGraph I
  gridLess := gridLessGraph I

theorem markedCircleRiskNames_probabilities {I : Type} (T : Name I) (n : ℕ) :
    let d := markedCircleRiskNames T n
    (⊤ : B I) ≤ bSet.is_function d.testComplete d.reals d.testMeasure ⊓
      bSet.is_function d.trainComplete d.reals d.trainMeasure :=
  le_inf (markedCircleCompletedProbabilityGraph_is_function I) (markedCircleIIDProbabilityGraph_is_function I n)

/-- The risk formula's section expectation is an actual probability lookup
on the canonical success event of the circle rule. -/
theorem markedCircleRiskNames_sectionProbability {I : Type} (T : Name I) (n : ℕ) (rule t s p : Name I) :
    let d := markedCircleRiskNames T n
    sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p =
      (bSet.pair (actualSuccessSection rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing) p
        ∈ᴮ markedCircleCompletedProbabilityGraph I) :=
  sectionProbabilityValue_actualLookup _ _ _ _ _ _ _ _ _ _

theorem markedCircleRiskNames_upper_realize {I : Type} (T : Name I) (n : ℕ) (p : Name I) :
    boolean_realize_bounded_formula (S := V (B I)) ((markedCircleRiskNames T n).arguments p)
      riskUpperFormula DVec.nil = riskUpperValue (markedCircleRiskNames T n) p :=
  riskUpperFormula_realize _ _

theorem markedCircleRiskNames_lower_realize {I : Type} (T : Name I) (n : ℕ) (p : Name I) :
    boolean_realize_bounded_formula (S := V (B I)) ((markedCircleRiskNames T n).arguments p)
      riskLowerFormula DVec.nil = riskLowerValue (markedCircleRiskNames T n) p :=
  riskLowerFormula_realize _ _

#print axioms markedCircleRiskNames_probabilities
#print axioms markedCircleRiskNames_sectionProbability
#print axioms markedCircleRiskNames_lower_realize

end A4MarkedCircle
