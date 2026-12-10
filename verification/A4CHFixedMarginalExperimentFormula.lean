import A4CHPresentedStagedCollapse
import A4CHNamedProbabilityLawFormula

/-! The first-order legal base experiment used by the staged learning
comparison. The four arithmetic arguments are shared with the risk calculations. -/

open Fol A4BooleanReal A4Borel A4SectionRisk A4RiskSeries collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- Free arguments in order: input and label presentations (carrier,
Borel family, generator family and its enumeration), concepts, sample and
repeat functions, marginal graph and its null family, reals, addition,
zero and one. -/
def fixedMarginalExperimentFormula : F 17 :=
  bd_and (bd_and (bd_and (bd_and
    (PaperFormula.instantiate countableBorelPresentationFormula
      (.cons (v 1) (.cons (v 0) (.cons (v 2) (.cons (v 3) .nil)))))
    (PaperFormula.instantiate countableBorelPresentationFormula
      (.cons (v 5) (.cons (v 4) (.cons (v 6) (.cons (v 7) .nil))))))
    (PaperFormula.instantiate borelConceptClassFormula
      (.cons (v 8) (.cons (v 0) (.cons (v 4) (.cons (v 1) (.cons (v 5) .nil)))))))
    (PaperFormula.instantiate iidScheduleFormula (.cons (v 9) (.cons (v 10) .nil))))
    (PaperFormula.instantiate namedProbabilityLawFormula
      (.cons (v 11) (.cons (v 1) (.cons (v 0) (.cons (v 13) (.cons (v 15) (.cons (v 16)
        (.cons (v 12) (.cons (v 14) .nil)))))))))

def fixedMarginalExperimentArguments
    (X σ CX gX Y τ CY gY H samples repeats graph nulls real add zero one : bSet B) :
    DVec (bSet B) 17 :=
  .cons X (.cons σ (.cons CX (.cons gX (.cons Y (.cons τ (.cons CY (.cons gY (.cons H
    (.cons samples (.cons repeats (.cons graph (.cons nulls (.cons real (.cons add (.cons zero (.cons one .nil))))))))))))))))

theorem fixedMarginalExperimentFormula_realize (X σ CX gX Y τ CY gY H samples repeats graph nulls real add zero one : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (fixedMarginalExperimentArguments X σ CX gX Y τ CY gY H samples repeats graph nulls real add zero one)
      fixedMarginalExperimentFormula .nil =
    (boolean_realize_bounded_formula (S := V B) (.cons σ (.cons X (.cons CX (.cons gX .nil))))
      countableBorelPresentationFormula .nil ⊓
    boolean_realize_bounded_formula (S := V B) (.cons τ (.cons Y (.cons CY (.cons gY .nil))))
      countableBorelPresentationFormula .nil) ⊓
    boolean_realize_bounded_formula (S := V B) (.cons H (.cons X (.cons Y (.cons σ (.cons τ .nil)))))
      borelConceptClassFormula .nil ⊓
    boolean_realize_bounded_formula (S := V B) (.cons samples (.cons repeats .nil)) iidScheduleFormula .nil ⊓
    boolean_realize_bounded_formula (S := V B) (namedProbabilityLawArguments X σ graph real zero one nulls add)
      namedProbabilityLawFormula .nil := by
  simp only [fixedMarginalExperimentFormula,fixedMarginalExperimentArguments,namedProbabilityLawArguments,
    boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth]
  rfl

/-- The actual legal-base predicate supplies all input hypotheses of the
collapse refutation, when its arithmetic arguments have canonical interpretations. -/
theorem exists_collapse_fixedMarginal_staged_false {G : 𝔹_collapse}
    {X Y CX CY gX gY H graph nulls samples repeats : CollapseBorelName}
    (h : G ≤ boolean_realize_bounded_formula (S := V 𝔹_collapse)
      (fixedMarginalExperimentArguments X (generatedBorelName X CX) CX gX
        Y (generatedBorelName Y CY) CY gY H samples repeats graph nulls
        (roundedCutCarrier 𝔹_collapse) (namedProbabilityCutAdditionGraph 𝔹_collapse) (checkedCut 0) (checkedCut 1))
      fixedMarginalExperimentFormula .nil)
    (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ μ : NamedProbabilityCutReading G X (generatedBorelName X CX) graph nulls,
      ∃ K : ∀ k : ℕ, NamedIidTrainingRiskLaws μ k (collapseSingleReadouts k X Y H template),
        ∃ L : ∀ k r : ℕ, NamedSplitIidRiskLaws (K k).train (K k).test r (collapseProductReadouts r (K k).d template),
          let single (k : ℕ) := atomicGridNames (K k).d
          let product (k r : ℕ) := atomicGridNames (L k r).d
          let d := namedIidStageCutRelations samples repeats single product
          let S := namedIidSingleStageTable samples single
          let J := namedIidProductStageTable samples repeats product
          G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
            (.cons d.margin (.cons S (.cons J (.cons d.order (.cons d.rationals (.cons d.positiveRationals .nil))))))
              stagedLearningFormula .nil)ᶜ := by
  rw [fixedMarginalExperimentFormula_realize] at h
  exact exists_collapse_presented_iid_staged_false
    (namedProbabilityCutGraph_of_canonicalLawFormula (h.trans inf_le_right))
    (h.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
    (h.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
    (h.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))) samples repeats
    (h.trans (inf_le_left.trans inf_le_right)) template

#print axioms fixedMarginalExperimentFormula_realize
#print axioms exists_collapse_fixedMarginal_staged_false
end A4CH
