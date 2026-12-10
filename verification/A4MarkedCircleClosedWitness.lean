import A4MarkedCircleCanonicalExperiment
import A4NamedCircleBorelTargets
import A4StagedComparisonLocal

/-! The actual marked-circle stage witness proves the closed learning
sentence once its single-task lower cuts and repeat-task upper cuts
are transferred to the canonical risk names. -/

open Fol Lattice A4RationalCovers A4SectionRisk A4RiskSeries A4CH collapse_algebra
open LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Cardinal Classical

noncomputable section
namespace A4MarkedCircle

private abbrev RandomB (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev SeparationB := RandomB Coordinates
private abbrev T : bSet SeparationB := smallLebesgueCutFamily

private theorem circleCountSequence_functional (I : Type) :
    (⊤ : RandomB I) ≤ bSet.is_func (circleCountSequence I) :=
  namedNaturalSequence_functional (fun n => bSet.of_nat (n+1))

private theorem circleCountSequence_band (I : Type) (n : ℕ) :
    (⊤ : RandomB I) ≤ namedIidCountBand (circleCountSequence I) n (n+1) :=
  namedNaturalSequence_pair (fun i => bSet.of_nat (i+1)) n

/-- The actual single table uses the experiment at sample count (n+1). -/
theorem circleCanonicalExperiment_singleCut {I : Type} (T : bSet (RandomB I)) (n : ℕ) (q : ℚ) :
    stageValue .lower (rationalNameTag q) (bSet.of_nat n) ((circleCanonicalExperiment T).nth' 17) =
      riskLowerValue ((circleCanonicalStageReference T).single (n+1)) (rationalNameTag q) := by
  let p := circleCanonicalStageReference T
  let R := circleCountSequence I
  change stageValue .lower (rationalNameTag q) (bSet.of_nat n) (namedIidSingleStageTable R p.single) = _
  refine (stageValue_namedIidSingleStageTable R p.single n q).trans ?_
  have h := namedIidCountCut_eq_on (D := (⊤ : RandomB I)) (circleCountSequence_functional I) le_rfl
    (fun k q => riskLowerValue (p.single k) (rationalNameTag q)) n (n+1) q (circleCountSequence_band I n)
  simpa only [top_inf_eq] using h

/-- The actual split table uses sample count and repeat count (n+1). -/
theorem circleCanonicalExperiment_productCut {I : Type} (T : bSet (RandomB I)) (n : ℕ) (q : ℚ) :
    stageValue .upper (rationalNameTag q) (bSet.of_nat n) ((circleCanonicalExperiment T).nth' 18) =
      riskUpperValue ((circleCanonicalStageReference T).product (n+1) (n+1)) (rationalNameTag q) := by
  let p := circleCanonicalStageReference T
  let R := circleCountSequence I
  change stageValue .upper (rationalNameTag q) (bSet.of_nat n) (namedIidProductStageTable R R p.product) = _
  refine (stageValue_namedIidProductStageTable R R p.product n q).trans ?_
  have h := namedIidRepeatedUpperCut_eq_on (D := (⊤ : RandomB I))
    (circleCountSequence_functional I) (circleCountSequence_functional I) le_rfl
    (fun k r q => riskUpperValue (p.product k r) (rationalNameTag q)) n (n+1) (n+1) q
    (circleCountSequence_band I n) (circleCountSequence_band I n)
  simpa only [top_inf_eq] using h

/-- Every established single-task lower cut holds for the canonical witness. -/
def markedCircleSingleLowerCutTransfer : Prop :=
  ∀ (n : ℕ) (q : ℚ), riskLowerValue (markedCircleRiskNames T (n+1)) (rationalNameTag q) ≤
    riskLowerValue ((circleCanonicalStageReference T).single (n+1)) (rationalNameTag q)

/-- Every established repetition upper cut holds for the canonical witness. -/
def markedCircleProductUpperCutTransfer : Prop :=
  ∀ (n : ℕ) (q : ℚ), riskUpperValue (markedCircleProductRiskNames T (n+1) (n+1)) (rationalNameTag q) ≤
    riskUpperValue ((circleCanonicalStageReference T).product (n+1) (n+1)) (rationalNameTag q)

theorem circleCanonicalExperiment_separatedStages_of_cut_le
    (hL : markedCircleSingleLowerCutTransfer) (hU : markedCircleProductUpperCutTransfer) :
    (⊤ : SeparationB) ≤ separatedStagesValue (circleCanonicalExperiment T) := by
  let d := circleCanonicalExperiment T
  let R := circleCountSequence Coordinates
  let S := fixedRiskStageTable (fun n => markedCircleRiskNames T (n+1))
  let J := fixedRiskStageTable (fun n => markedCircleProductRiskNames T (n+1) (n+1))
  have hMono := stagedLearningWithRepeat_mono_on (G := (⊤ : SeparationB)) R S J (d.nth' 17) (d.nth' 18)
    (fun n q => by
      rw [top_inf_eq,stageValue_fixedRiskStageTable]
      exact (hU n q).trans_eq (circleCanonicalExperiment_productCut T n q).symm)
    (fun n q => by
      rw [top_inf_eq,stageValue_fixedRiskStageTable]
      exact (hL n q).trans_eq (circleCanonicalExperiment_singleCut T n q).symm)
  rw [top_inf_eq] at hMono
  exact randomModel_markedCircle_withRepeat_top.trans hMono

/-- The random Boolean-valued model satisfies the same closed sentence
that the collapse model refutes, under the two stated risk transports. -/
theorem randomModel_fixedMarginalIidSeparationSentence_true_of_cut_le
    (hL : markedCircleSingleLowerCutTransfer) (hU : markedCircleProductUpperCutTransfer) :
    (⊤ : SeparationB) ≤ boolean_realize_sentence (V SeparationB) fixedMarginalIidSeparationSentence :=
  fixedMarginalSeparationSentence_true_of_witness fixedMarginalIidStageLegality (circleCanonicalExperiment T)
    (circleCanonicalExperiment_baseLegal T
      (markedCircleFunctionalTargets_borelFormula T smallLebesgueCutFamily_subset_circleParamSpace))
    (circleCanonicalExperiment_stageLegal T)
    (circleCanonicalExperiment_separatedStages_of_cut_le hL hU)

theorem independence_of_fixedMarginalIidSeparationSentence_of_cut_le
    (hL : markedCircleSingleLowerCutTransfer) (hU : markedCircleProductUpperCutTransfer) :
    independent ZFC fixedMarginalIidSeparationSentence := by
  constructor
  · apply unprovable_of_model_neg (V 𝔹_collapse) bSet_models_ZFC nontrivial_bot_lt_top
    change (⊤ : 𝔹_collapse) ≤ boolean_realize_sentence (V 𝔹_collapse)
      (bd_not fixedMarginalIidSeparationSentence : sentence L_ZFC)
    rw [boolean_realize_sentence_not]
    exact collapse_fixedMarginalIidSeparationSentence_false
  · exact unprovable_of_model_neg (V SeparationB) bSet_models_ZFC nontrivial_bot_lt_top
      (forced_in_not.mpr (randomModel_fixedMarginalIidSeparationSentence_true_of_cut_le hL hU))

#print axioms circleCanonicalExperiment_singleCut
#print axioms circleCanonicalExperiment_productCut
#print axioms randomModel_fixedMarginalIidSeparationSentence_true_of_cut_le
#print axioms independence_of_fixedMarginalIidSeparationSentence_of_cut_le

end A4MarkedCircle