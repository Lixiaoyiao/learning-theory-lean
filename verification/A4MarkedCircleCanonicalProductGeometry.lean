import A4MarkedCircleCanonicalExperiment
import A4CHNamedTrainingProductRecordBijection
import A4NamedCircleProductProbabilityData
import A4CHNamedSplitProductReadout

/-! The two marked-circle product presentations agree on test inputs and
labels. The canonical geometry exposes the actual taskwise readout graphs. -/

open A4CH A4SectionRisk A4RationalCovers LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Name (I : Type) := RandomRationalName I

theorem circleCanonicalProduct_testing_eq {I : Type} (T : Name I) (n r : ℕ) :
    ((circleCanonicalStageReference T).product n r).testing = (markedCircleProductRiskNames T r n).testing := by
  let p := circleCanonicalStageReference T
  change (p.productLaw n r).d.testing = markedCircleIIDCarrier I r
  rw [(p.productLaw n r).layout.2, (p.singleLaw n).layout.2]
  exact (circleTupleCarrier_eq_namedIidCarrier (markedCircleInputCarrier I) r).symm

theorem circleCanonicalProduct_labelCarrier_eq {I : Type} (T : Name I) (n r : ℕ) :
    ((circleCanonicalStageReference T).product n r).labelCarrier =
      (markedCircleProductRiskNames T r n).labelCarrier := by
  let p := circleCanonicalStageReference T
  change (p.productLaw n r).d.labelCarrier = circleTupleCarrier (markedCircleLabelCarrier I) r
  rw [(p.productLaw n r).readouts.2.2.2.1]
  change namedIidCarrier r (p.singleLaw n).d.labelCarrier = _
  rw [(p.singleLaw n).readouts.2.2.2.1]
  exact (circleTupleCarrier_eq_namedIidCarrier (markedCircleLabelCarrier I) r).symm

theorem circleCanonicalProduct_targets_eq {I : Type} (T : Name I) (n r : ℕ) :
    ((circleCanonicalStageReference T).product n r).targets =
      namedIidCarrier r (markedCircleFunctionalTargets T) := by
  let p := circleCanonicalStageReference T
  change (p.productLaw n r).d.targets = _
  rw [(p.productLaw n r).readouts.2.2.2.2]
  change namedIidCarrier r (p.singleLaw n).d.targets = _
  rw [(p.singleLaw n).readouts.2.2.2.2]
  rfl

theorem circleCanonicalProduct_training_eq {I : Type} (T : Name I) (n r : ℕ) :
    ((circleCanonicalStageReference T).product n r).training =
      namedIidCarrier r (namedIidTrainingTuple (markedCircleInputCarrier I) n) := by
  let p := circleCanonicalStageReference T
  change (p.productLaw n r).d.training = _
  rw [(p.productLaw n r).layout.1, (p.singleLaw n).layout.1]

theorem circleCanonicalProduct_obsCarrier_eq {I : Type} (T : Name I) (n r : ℕ) :
    ((circleCanonicalStageReference T).product n r).obsCarrier =
      namedIidCarrier r (namedIidTrainingTuple (markedCircleLabelCarrier I) n) := by
  let p := circleCanonicalStageReference T
  change (p.productLaw n r).d.obsCarrier = _
  rw [(p.productLaw n r).readouts.2.2.1]
  change namedIidCarrier r (p.singleLaw n).d.obsCarrier = _
  rw [(p.singleLaw n).readouts.2.2.1]
  rfl

theorem circleCanonicalProduct_obsGraph_eq {I : Type} (T : Name I) (n r : ℕ) :
    let X := markedCircleInputCarrier I
    let Y := markedCircleLabelCarrier I
    let H := markedCircleFunctionalTargets T
    ((circleCanonicalStageReference T).product n r).obsGraph =
      namedSplitProductReadoutGraph r H (namedIidTrainingTuple X n) X (namedIidTrainingTuple Y n)
        (namedJointObservationGraph n H X Y) := by
  let p := circleCanonicalStageReference T
  let a := (p.singleLaw n).d
  change (p.productLaw n r).d.obsGraph = _
  rw [(p.productLaw n r).readouts.1]
  change namedSplitProductReadoutGraph r a.targets a.training a.testing a.obsCarrier a.obsGraph = _
  rw [(p.singleLaw n).readouts.1, (p.singleLaw n).readouts.2.2.1,
    (p.singleLaw n).readouts.2.2.2.2, (p.singleLaw n).layout.1, (p.singleLaw n).layout.2]
  rfl

theorem circleCanonicalProduct_labelGraph_eq {I : Type} (T : Name I) (n r : ℕ) :
    let X := markedCircleInputCarrier I
    let Y := markedCircleLabelCarrier I
    let H := markedCircleFunctionalTargets T
    ((circleCanonicalStageReference T).product n r).labelGraph =
      namedSplitProductReadoutGraph r H (namedIidTrainingTuple X n) X Y
        (namedJointLabelGraph H (namedIidTrainingTuple X n) X Y) := by
  let p := circleCanonicalStageReference T
  let a := (p.singleLaw n).d
  change (p.productLaw n r).d.labelGraph = _
  rw [(p.productLaw n r).readouts.2.1]
  change namedSplitProductReadoutGraph r a.targets a.training a.testing a.labelCarrier a.labelGraph = _
  rw [(p.singleLaw n).readouts.2.1, (p.singleLaw n).readouts.2.2.2.1,
    (p.singleLaw n).readouts.2.2.2.2, (p.singleLaw n).layout.1, (p.singleLaw n).layout.2]
  rfl

#print axioms circleCanonicalProduct_testing_eq
#print axioms circleCanonicalProduct_obsGraph_eq
#print axioms circleCanonicalProduct_labelGraph_eq

end A4MarkedCircle