import A4CHCanonicalStageRows

/-! The canonical rows constructed from a Borel law satisfy the very
same first-order validators used in the collapse refutation. -/

open Fol Lattice A4RiskSeries A4Borel A4SectionRisk A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
namespace CanonicalIidStageReference

open private interp from A4CHLegalStageTransport
open private stageSingleReadouts stageProductReadouts observation_typed label_typed from A4CHCanonicalStageRows

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {G : B} {X σ graph N Y H : bSet B} {μ : NamedProbabilityCutReading G X σ graph N}
variable (p : CanonicalIidStageReference μ Y H)

private theorem decodeStage_stageFields (d : ModelRiskCutNames B) : decodeStage (stageFields d) = d := by
  cases d
  rfl

set_option maxHeartbeats 1700000 in
theorem canonicalSingleRowRequirements (data : DVec (bSet B) 19) (n k : ℕ)
    (hX : data.nth' 0 = X) (hσ : data.nth' 1 = σ)
    (hY : data.nth' 4 = Y) (hH : data.nth' 8 = H) (hGraph : data.nth' 11 = graph) :
    G ≤ singleRowRequirements singleStageProbabilityClause riskStageArithmeticFormula data n k
      (stageFields (p.single k)) := by
  let K := p.singleLaw k
  let a := p.single k
  change G ≤ singleRowRequirements singleStageProbabilityClause riskStageArithmeticFormula data n k (stageFields a)
  apply le_inf
  · change G ≤ interp (iidSingleStageGeometryArguments (decodeStage (stageFields a))
      (bSet.of_nat k) (data.nth' 0) (data.nth' 4) (data.nth' 8)) iidSingleStageGeometryFormula
    rw [decodeStage_stageFields,hX,hY,hH]
    have hGeom : G ≤ iidSingleStageGeometryValue a k X Y H := by
      change G ≤ iidSingleStageGeometryValue K.d k X Y H
      rw [iidSingleStageGeometryValue,K.readouts.1,K.readouts.2.1,K.readouts.2.2.1,K.readouts.2.2.2.1,
        K.readouts.2.2.2.2,K.layout.1,K.layout.2]
      exact le_inf bSet.bv_refl (le_inf bSet.bv_refl (le_inf bSet.bv_refl
        (le_inf bSet.bv_refl (le_inf bSet.bv_refl (le_inf bSet.bv_refl bSet.bv_refl)))))
    exact ((le_inf le_rfl hGeom).trans_eq
      (iidSingleStageGeometryFormula_realize_checked a k X Y H p.typedClass).symm).trans inf_le_right
  · apply le_inf
    · change G ≤ boolean_realize_bounded_formula (S := V B)
        (singleRowEnvironment data (data.nth' 17) (bSet.of_nat n) (bSet.of_nat k) (stageFields a))
        singleStageProbabilityClause .nil
      rw [singleStageProbabilityClause_realize,decodeStage_stageFields,hX,hσ,hGraph]
      apply (namedSingleStageProbabilityFormula_iff_reference_on_band μ p.series p.functional p.singletons
        le_rfl k bSet.bv_refl a (stageSingleReadouts k X Y H p.template)).mpr
      exact le_inf bSet.bv_refl (le_inf bSet.bv_refl (le_inf bSet.bv_refl
        (le_inf bSet.bv_refl bSet.bv_refl)))
    · exact le_top.trans (atomicGridNames_satisfies_riskStageArithmeticFormula K.d K.real_order)

set_option maxHeartbeats 1900000 in
theorem canonicalSplitRowRequirements (data : DVec (bSet B) 19) (n k r : ℕ) :
    G ≤ splitRowRequirements splitStageProbabilityClause riskStageArithmeticFormula data n r
      (stageFields (p.product k r)) (stageFields (p.single k)) := by
  let K := p.singleLaw k
  let L := p.productLaw k r
  let a := p.single k
  let b := p.product k r
  change G ≤ splitRowRequirements splitStageProbabilityClause riskStageArithmeticFormula data n r (stageFields b) (stageFields a)
  apply le_inf
  · change G ≤ interp (iidSplitStageGeometryArguments (decodeStage (stageFields b))
      (decodeStage (stageFields a)) (bSet.of_nat r)) iidSplitStageGeometryFormula
    rw [decodeStage_stageFields,decodeStage_stageFields]
    have hGeom : G ≤ iidSplitStageGeometryValue L.d K.d r := by
      rw [iidSplitStageGeometryValue,L.readouts.1,L.readouts.2.1,L.readouts.2.2.1,
        L.readouts.2.2.2.1,L.readouts.2.2.2.2,L.layout.1,L.layout.2]
      exact le_inf bSet.bv_refl (le_inf bSet.bv_refl (le_inf bSet.bv_refl
        (le_inf bSet.bv_refl (le_inf bSet.bv_refl (le_inf bSet.bv_refl bSet.bv_refl)))))
    change G ≤ interp (iidSplitStageGeometryArguments L.d K.d (bSet.of_nat r)) iidSplitStageGeometryFormula
    exact ((le_inf le_rfl hGeom).trans_eq (iidSplitStageGeometryFormula_realize_checked L.d K.d r
      (observation_typed p k) (label_typed p k)).symm).trans inf_le_right
  · apply le_inf
    · change G ≤ boolean_realize_bounded_formula (S := V B)
        (splitRowEnvironment data (data.nth' 18) (bSet.of_nat n) (bSet.of_nat r) (stageFields b) (stageFields a))
        splitStageProbabilityClause .nil
      rw [splitStageProbabilityClause_realize,decodeStage_stageFields,decodeStage_stageFields]
      apply (namedSplitStageProbabilityFormula_iff_reference_on_band K.train K.test (p.trainSeries k) (p.testSeries k)
        (p.train_functional k) (p.test_functional k) le_rfl r bSet.bv_refl b a
        (stageProductReadouts r K.d p.template)
        bSet.bv_refl bSet.bv_refl bSet.bv_refl bSet.bv_refl bSet.bv_refl bSet.bv_refl).mpr
      exact le_inf bSet.bv_refl (le_inf bSet.bv_refl (le_inf bSet.bv_refl
        (le_inf bSet.bv_refl bSet.bv_refl)))
    · exact le_top.trans (atomicGridNames_satisfies_riskStageArithmeticFormula L.d L.real_order)

#print axioms canonicalSingleRowRequirements
#print axioms canonicalSplitRowRequirements
end CanonicalIidStageReference
end A4CH
