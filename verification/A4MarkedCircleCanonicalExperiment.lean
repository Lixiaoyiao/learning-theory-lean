import A4FixedMarginalIidSeparationSentence
import A4CHCanonicalStageWitness
import A4CHCanonicalStageLegalityWitness
import A4NamedCircleBorelLaw
import A4NamedCircleFunctionalTargets

/-! The stage tables for the actual random marked-circle marginal
satisfy the closed sentence's stage validator. -/

open Fol Lattice A4RationalCovers A4RiskSeries A4SectionRisk A4BooleanReal
open LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Cardinal Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedPositiveNaturalSequence_schedule (r : ℕ → ℕ) (hPos : ∀ n, 0 < r n) :
    let f := namedNaturalSequence (fun n => (bSet.of_nat (r n) : bSet B))
    (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B) (.cons f (.cons f .nil)) iidScheduleFormula .nil := by
  let a (n : ℕ) : bSet B := bSet.of_nat (r n)
  let f := namedNaturalSequence a
  dsimp only
  rw [iidScheduleFormula_realize]
  have hFn : (⊤ : B) ≤ bSet.is_function bSet.omega bSet.omega f := by
    refine le_inf (namedNaturalSequence_typed a (fun _ => bSet.of_nat_mem_omega)) ?_
    rw [bSet.subset_unfold]
    apply le_iInf
    intro i
    rw [← _root_.deduction]
    exact bSet.prod_mem (le_top.trans bSet.of_nat_mem_omega) (le_top.trans bSet.of_nat_mem_omega)
  refine le_inf (le_inf hFn hFn) ?_
  let P (i : bSet B) : B := (bSet.pair i (bSet.of_nat 0) ∈ᴮ f)ᶜ
  change (⊤ : B) ≤ ⨅ i : bSet B, (i ∈ᴮ bSet.omega) ⟹ P i
  rw [omega_indexed_forall P (bSet.B_ext_neg (h := bSet.B_ext_pair_mem_left))]
  apply le_iInf
  intro n
  have h : (bSet.pair (bSet.of_nat n) (bSet.of_nat 0) ∈ᴮ f) ≤ ⊥ :=
    (bSet.eq_of_is_func_of_eq (le_top.trans (namedNaturalSequence_functional a))
      bSet.bv_refl le_rfl (le_top.trans (namedNaturalSequence_pair a n))).trans_eq
      (bSet.of_nat_inj' (Nat.ne_of_gt (hPos n)).symm)
  change (⊤ : B) ≤ (bSet.pair (bSet.of_nat n) (bSet.of_nat 0) ∈ᴮ f)ᶜ
  rw [h.antisymm bot_le,compl_bot]

end A4CH

namespace A4MarkedCircle
open A4CH
open private fromFin from A4RiskSeriesFormula

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (B I)

def circleBorelReading (I : Type) : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I)
    (circleTaggedBorel I 3) (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I) :=
  Classical.choice (markedCircleBorelProbabilityGraph_law I).exists_reading

private theorem circleInputSingletons (I : Type) :
    (⊤ : B I) ≤ ⨅ x : Name I, (x ∈ᴮ markedCircleInputCarrier I) ⟹
      (({x} : Name I) ∈ᴮ circleTaggedBorel I 3) := by
  have hs := (circleTaggedBorel_presentation I 3).trans_eq (countableBorelPresentationFormula_realize
    (circleTaggedBorel I 3) (circleTaggedCarrier I 3) (circleTaggedGenerators I 3) (circleTaggedEnumeration I 3))
  obtain ⟨E,hE,hSep⟩ := exists_generator_readings
    (hs.trans (inf_le_left.trans inf_le_left)) (hs.trans (inf_le_left.trans inf_le_right))
    (hs.trans (inf_le_right.trans inf_le_right))
  refine le_iInf fun x => _root_.deduction.mp ?_
  exact namedSingleton_measurable_of_countable_separation E
    (inf_le_left.trans (markedCircleBorelProbabilityGraph_law I).sigma)
    (fun i => inf_le_left.trans (hE i))
    (fun y z => (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left))).trans (hSep y z))
    inf_le_right

def circleCanonicalStageReference {I : Type} (T : Name I) :
    CanonicalIidStageReference (circleBorelReading I) (markedCircleLabelCarrier I) (markedCircleFunctionalTargets T) :=
  ⟨(markedCircleBorelProbabilityGraph_law I).function.trans (inf_le_left.trans inf_le_left),
    circleInputSingletons I,markedCircleFunctionalTargets_subset T,
    decodeStage (fromFin (fun _ : Fin 23 => ∅))⟩

def circleCountSequence (I : Type) : Name I :=
  namedNaturalSequence (fun n => bSet.of_nat (n+1))

private def circleExperimentBase {I : Type} (T : Name I) : DVec (Name I) 17 :=
  fixedMarginalExperimentArguments (markedCircleInputCarrier I) (circleTaggedBorel I 3)
    (circleTaggedGenerators I 3) (circleTaggedEnumeration I 3)
    (markedCircleLabelCarrier I) (circleTaggedBorel I 4) (circleTaggedGenerators I 4) (circleTaggedEnumeration I 4)
    (markedCircleFunctionalTargets T) (circleCountSequence I) (circleCountSequence I) (markedCircleBorelProbabilityGraph I)
    (markedCircleNullFamily I) (roundedCutCarrier (B I)) (namedProbabilityCutAdditionGraph (B I))
    (checkedCut 0) (checkedCut 1)

def circleCanonicalExperiment {I : Type} (T : Name I) : DVec (Name I) 19 :=
  let p := circleCanonicalStageReference T
  let R := circleCountSequence I
  ((circleExperimentBase T).concat (namedIidSingleStageTable R p.single)).concat (namedIidProductStageTable R R p.product)

theorem circleCanonicalExperiment_stageLegal {I : Type} (T : Name I) :
    (⊤ : B I) ≤ boolean_realize_bounded_formula (S := V (B I)) (circleCanonicalExperiment T)
      fixedMarginalIidStageLegality .nil := by
  let p := circleCanonicalStageReference T
  let d := circleCanonicalExperiment T
  apply canonicalTables_satisfy_iidStageLegality singleStageProbabilityClause splitStageProbabilityClause
    riskStageArithmeticFormula d p.single p.product rfl rfl
  · change (⊤ : B I) ≤ boolean_realize_bounded_formula (S := V (B I)) d experimentBaseArithmeticFormula .nil
    rw [experimentBaseArithmeticFormula_realize]
    exact le_inf (le_inf bSet.bv_refl bSet.bv_refl) (le_inf bSet.bv_refl bSet.bv_refl)
  · intro n k
    exact le_top.trans (p.canonicalSingleRowRequirements d n k rfl rfl rfl rfl rfl)
  · intro n k r
    exact le_top.trans (p.canonicalSplitRowRequirements d n k r)

theorem circleCanonicalExperiment_baseLegal {I : Type} (T : Name I)
    (hConcepts : (⊤ : B I) ≤ boolean_realize_bounded_formula (S := V (B I))
      (.cons (markedCircleFunctionalTargets T) (.cons (markedCircleInputCarrier I)
        (.cons (markedCircleLabelCarrier I) (.cons (circleTaggedBorel I 3) (.cons (circleTaggedBorel I 4) .nil)))))
      borelConceptClassFormula .nil) :
    (⊤ : B I) ≤ fixedMarginalBaseValue (circleCanonicalExperiment T) := by
  change (⊤ : B I) ≤ boolean_realize_bounded_formula (S := V (B I)) (circleExperimentBase T)
    fixedMarginalExperimentFormula .nil
  rw [circleExperimentBase,fixedMarginalExperimentFormula_realize]
  exact le_inf (le_inf (le_inf (le_inf (circleTaggedBorel_presentation I 3) (circleTaggedBorel_presentation I 4))
    hConcepts) (namedPositiveNaturalSequence_schedule (fun n => n+1) (fun n : ℕ => Nat.succ_pos n)))
    (markedCircleBorelProbabilityLaw_formula I)

#print axioms circleCanonicalExperiment_stageLegal
#print axioms circleCanonicalExperiment_baseLegal
end A4MarkedCircle

