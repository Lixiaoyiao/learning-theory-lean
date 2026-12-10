import A4MarkedCircleClosedWitness
import A4MarkedCircleSingleDecisionKeys
import A4MarkedCircleProductDecisionKeys
import A4NamedCircleCompletionExact
import A4MarkedCircleCanonicalArithmetic

/-! The remaining data for comparing the original marked-circle
risk and the canonical risk are the completed probability laws. -/

open Lattice A4RationalCovers A4RiskSeries A4SectionRisk A4CH LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Completed probability compatibility for a recoding of records. -/
structure StageCompletedLawAgreement (G : B) (a b : ModelRiskCutNames B)
    (R : TrainingRowLink G a.training b.training) : Prop where
  forward : TrainingEventsForward a b R
  backward : TrainingEventsForward b a R.symm
  leftTrain : G ≤ bSet.is_function a.trainComplete a.reals a.trainMeasure
  rightTrain : G ≤ bSet.is_function b.trainComplete b.reals b.trainMeasure
  leftNull : G ≤ a.trainNull ⊆ᴮ a.trainComplete
  testComplete : G ≤ a.testComplete =ᴮ b.testComplete
  testMeasure : G ≤ a.testMeasure =ᴮ b.testMeasure

theorem StageCompletedLawAgreement.decisionRelabeling {G : B} {a b : ModelRiskCutNames B}
    {R : TrainingRowLink G a.training b.training} (law : StageCompletedLawAgreement G a b R)
    {back : bSet B → bSet B} {keys : bSet B} (geo : StageDecisionKeyConversion G a b R back keys)
    (targets : ∀ u : bSet B, G ⊓ (u ∈ᴮ b.targets) ≤ back u ∈ᴮ a.targets)
    (arithmetic : CutThresholdAgreement G a b) (grid : GridTraceAgreement G a b)
    (floor : G ≤ a.floor =ᴮ b.floor) (less : G ≤ a.realRatLess =ᴮ b.realRatLess) :
    StageDecisionRelabeling G a b R back :=
  ⟨targets,law.forward,law.backward,law.leftTrain,law.rightTrain,law.leftNull,
    law.testComplete,floor,less,arithmetic,grid,geo.convertRule law.testMeasure⟩

end A4SectionRisk

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The original single-stage risk experiment with the already
validated arithmetic replaced by the common canonical names. -/
abbrev circleOriginalSingleStage {I : Type} (T : Name I) (n : ℕ) :=
  canonicalRiskArithmeticNames (markedCircleRiskNames T n)

/-- The original repeated-stage risk experiment with the same canonical arithmetic. -/
abbrev circleOriginalProductStage {I : Type} (T : Name I) (n r : ℕ) :=
  canonicalRiskArithmeticNames (markedCircleProductRiskNames T r n)

theorem markedCircleSingle_lowerCutTransfer_of_completedLaws {I : Type} (T : Name I) (n : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (laws : StageCompletedLawAgreement (⊤ : B I) ((circleCanonicalStageReference T).single n)
      (circleOriginalSingleStage T n) (circleSingleRowLink T n))
    (q : Name I) :
    riskLowerValue (markedCircleRiskNames T n) q ≤ riskLowerValue ((circleCanonicalStageReference T).single n) q := by
  have geo : StageDecisionKeyConversion (⊤ : B I) ((circleCanonicalStageReference T).single n)
      (circleOriginalSingleStage T n) (circleSingleRowLink T n)
      (markedCircleTargetFunction T) (circleSingleDecisionKeys T n) := by
    obtain ⟨hg,ht,hy,hO,hO',hL,hL',readouts⟩ := circleSingleDecisionKeyConversion T n hT
    refine ⟨hg,ht,hy,hO,hO',hL,hL',?_⟩
    intro D s s' u x hD hs hs' hr hu hx
    obtain ⟨p,p',y,hᵣ⟩ := readouts D s s' u x hD hs hs' hr hu hx
    exact ⟨p,p',y,hᵣ.leftObs,hᵣ.rightObs,hᵣ.leftLabel,hᵣ.rightLabel,hᵣ.leftObsLookup,
      hᵣ.rightObsLookup,hᵣ.leftLabelLookup,hᵣ.rightLabelLookup,hᵣ.keyLookup⟩
  have h := laws.decisionRelabeling geo (fun u => markedCircleTargetFunction_mem T u hT inf_le_right)
    ⟨bSet.bv_refl,bSet.bv_refl,bSet.bv_refl⟩
    ⟨bSet.bv_refl,bSet.bv_refl,bSet.bv_refl,bSet.bv_refl,bSet.bv_refl,bSet.bv_refl,bSet.bv_refl⟩
    bSet.bv_refl bSet.bv_refl
  rw [markedCircleRiskLower_canonicalArithmetic,← top_inf_eq (riskLowerValue (circleOriginalSingleStage T n) q)]
  exact h.riskLower q

theorem markedCircleProduct_upperCutTransfer_of_completedLaws {I : Type} (T : Name I) (n r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (laws : StageCompletedLawAgreement (⊤ : B I) (circleOriginalProductStage T n r)
      ((circleCanonicalStageReference T).product n r) (circleProductRowLink T n r))
    (q : Name I) :
    riskUpperValue (markedCircleProductRiskNames T r n) q ≤
      riskUpperValue ((circleCanonicalStageReference T).product n r) q := by
  have geo : StageDecisionKeyConversion (⊤ : B I) (circleOriginalProductStage T n r)
      ((circleCanonicalStageReference T).product n r) (circleProductRowLink T n r)
      (circleProductOldTarget T n r hT) (circleProductDecisionKeys T n r) := by
    obtain ⟨hg,ht,hy,hO,hO',hL,hL',readouts⟩ := circleProductDecisionKeyConversion T n r hT
    refine ⟨hg,ht,hy,hO,hO',hL,hL',?_⟩
    intro D s s' u x hD hs hs' hr hu hx
    obtain ⟨p,p',y,hᵣ⟩ := readouts D s s' u x hD hs hs' hr hu hx
    exact ⟨p,p',y,hᵣ.leftObs,hᵣ.rightObs,hᵣ.leftLabel,hᵣ.rightLabel,hᵣ.leftObsLookup,
      hᵣ.rightObsLookup,hᵣ.leftLabelLookup,hᵣ.rightLabelLookup,hᵣ.keyLookup⟩
  have h := laws.decisionRelabeling geo
    (fun u => (circleProductOldTarget_eval T n r hT u inf_le_right).1)
    ⟨bSet.bv_refl,bSet.bv_refl,bSet.bv_refl⟩
    ⟨bSet.bv_refl,bSet.bv_refl,bSet.bv_refl,bSet.bv_refl,bSet.bv_refl,bSet.bv_refl,bSet.bv_refl⟩
    bSet.bv_refl bSet.bv_refl
  rw [markedCircleProductRiskUpper_canonicalArithmetic,← top_inf_eq (riskUpperValue (circleOriginalProductStage T n r) q)]
  exact h.riskUpper q

theorem circleSingle_testCompletion_agrees {I : Type} (T : Name I) (n : ℕ) :
    (⊤ : B I) ≤ ((circleCanonicalStageReference T).single n).testComplete =ᴮ
      (circleOriginalSingleStage T n).testComplete :=
  bSet.bv_symm (markedCircleCompletion_eq_canonical (circleBorelReading I))

theorem circleSingle_testMeasure_agrees {I : Type} (T : Name I) (n : ℕ) :
    (⊤ : B I) ≤ ((circleCanonicalStageReference T).single n).testMeasure =ᴮ
      (circleOriginalSingleStage T n).testMeasure :=
  bSet.bv_symm (markedCircleCompletedProbabilityGraph_eq_canonical (circleBorelReading I))

#print axioms markedCircleProduct_upperCutTransfer_of_completedLaws
#print axioms circleSingle_testMeasure_agrees

#print axioms markedCircleSingle_lowerCutTransfer_of_completedLaws
end A4MarkedCircle
