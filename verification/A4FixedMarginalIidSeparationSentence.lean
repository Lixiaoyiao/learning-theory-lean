import A4CHCanonicalStageRows

/-! A closed first-order sentence asserting fixed-marginal IID risk
separation. The same row predicates certify geometry, probability, and
all arithmetic used by the cut formulas. -/

open Fol Lattice A4RiskSeries A4SectionRisk A4Borel A4BooleanReal collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private fromFin from A4RiskSeriesFormula

def fixedMarginalIidStageLegality : bounded_formula L_ZFC 19 :=
  iidStageLegalityFormula singleStageProbabilityClause splitStageProbabilityClause riskStageArithmeticFormula

/-- Separation with fixed input marginal and canonical single-task and
independent repetition experiments, for countably presented Borel data. -/
def fixedMarginalIidSeparationSentence : sentence L_ZFC :=
  fixedMarginalSeparationSentence fixedMarginalIidStageLegality

private def emptyStageTemplate : CollapseRiskNames :=
  decodeStage (fromFin (fun _ : Fin 23 => ∅))

set_option maxHeartbeats 6100000 in
/-- Every name assignment which satisfies the first-order legality
predicates in the actual collapse model has no staged separation. -/
theorem collapse_fixedMarginalIid_valid_assignment_false {G : 𝔹_collapse}
    (data : DVec CollapseBorelName 19)
    (hBase : G ≤ fixedMarginalBaseValue data)
    (hStages : G ≤ boolean_realize_bounded_formula (S := V 𝔹_collapse) data
      fixedMarginalIidStageLegality .nil) :
    G ≤ (separatedStagesValue data)ᶜ := by
  have hLegality := hStages.trans_eq
    (iidStageLegalityFormula_realize singleStageProbabilityClause splitStageProbabilityClause riskStageArithmeticFormula data)
  obtain ⟨hNormalized,hRawSigma,_⟩ := normalizedFixedMarginalBase data hBase
    (hLegality.trans (inf_le_left.trans inf_le_left))
  rw [normalizedMarginalArguments,fixedMarginalExperimentFormula_realize] at hNormalized
  let X := data.nth' 0
  let CX := data.nth' 2
  let Y := data.nth' 4
  let CY := data.nth' 6
  let H := data.nth' 8
  let graph := data.nth' 11
  let nulls := data.nth' 12
  let samples := data.nth' 9
  let repeats := data.nth' 10
  let σ := generatedBorelName X CX
  let τ := generatedBorelName Y CY
  have hLaw : NamedProbabilityCutGraph G X σ graph nulls :=
    namedProbabilityCutGraph_of_canonicalLawFormula (hNormalized.trans inf_le_right)
  have hX := hNormalized.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have hY := hNormalized.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have hH := hNormalized.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hSchedules := hNormalized.trans (inf_le_left.trans inf_le_right)
  have hX' := hX.trans_eq (countableBorelPresentationFormula_realize σ X CX (data.nth' 3))
  obtain ⟨E,hMeas,hSep⟩ := exists_generator_readings
    (hX'.trans (inf_le_left.trans inf_le_left)) (hX'.trans (inf_le_left.trans inf_le_right))
    (hX'.trans (inf_le_right.trans inf_le_right))
  have hIn : G ≤ ⨅ x : CollapseBorelName, (x ∈ᴮ X) ⟹ (({x} : CollapseBorelName) ∈ᴮ σ) := by
    apply le_iInf
    intro x
    rw [← _root_.deduction]
    exact namedSingleton_measurable_of_countable_separation E
      (inf_le_left.trans hLaw.sigma) (fun i => inf_le_left.trans (hMeas i))
      (fun y z => (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left))).trans (hSep y z))
      inf_le_right
  have ht : G ≤ H ⊆ᴮ bSet.functions X Y := by
    have hClass := hH.trans_eq (borelConceptClassFormula_realize H X Y σ τ)
    apply namedEvent_subset_of_mem
    intro f
    apply bSet.mem_functions_iff.mpr
    exact ((le_inf (inf_le_left.trans (hClass.trans (inf_le_right.trans (iInf_le _ f)))) inf_le_right).trans
      bv_imp_elim).trans inf_le_left
  obtain ⟨μ⟩ := hLaw.exists_reading
  let p : CanonicalIidStageReference μ Y H :=
    ⟨hLaw.function.trans (inf_le_left.trans inf_le_left),hIn,ht,emptyStageTemplate⟩
  have canonicalFalse := collapse_preparedStageGraphs_false μ hX hY hH samples repeats hSchedules
    p.template p.singleLaw p.productLaw
  have hc := legalStages_comparison_le singleStageProbabilityClause splitStageProbabilityClause
    riskStageArithmeticFormula data hStages p.single p.product
    (p.singleRows_exact data rfl rfl rfl rfl hRawSigma) (p.productRows_exact data)
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  exact (le_inf hc (inf_le_left.trans canonicalFalse)).trans inf_compl_eq_bot.le

/-- The actual CH collapse model refutes the closed learning sentence. -/
theorem collapse_fixedMarginalIidSeparationSentence_false :
    (⊤ : 𝔹_collapse) ≤ (boolean_realize_sentence (V 𝔹_collapse) fixedMarginalIidSeparationSentence)ᶜ := by
  apply fixedMarginalSeparationSentence_false_of_valid_cases
  intro data
  exact collapse_fixedMarginalIid_valid_assignment_false data
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)

#print axioms collapse_fixedMarginalIid_valid_assignment_false
#print axioms collapse_fixedMarginalIidSeparationSentence_false
end A4CH
