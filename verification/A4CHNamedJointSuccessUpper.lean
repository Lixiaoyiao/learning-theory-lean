import A4CHNamedJointSuccessAdmissibility
import A4CHBayesMixedAdmissibilityPlumbing
import A4CHMixedRuleRiskUpper
import A4CHBayesPrefixGoodHigh

/-! A jointly measurable named rule with the checked joint success
bound forces the literal all-target upper risk formula. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem modelRuleGraph_of_typed_function {Γ : B} (d : ModelRiskCutNames B) (rule : bSet B)
    (h : Γ ≤ bSet.is_function (modelDecisionDomain d) d.labelCarrier rule) :
    Γ ≤ ruleGraphValue rule d.training d.testing d.obsCarrier d.labelCarrier := by
  refine le_inf (h.trans (inf_le_left.trans inf_le_left)) ?_
  apply le_iInf
  intro s
  rw [← deduction]
  apply le_iInf
  intro x
  rw [← deduction]
  apply le_iInf
  intro a
  rw [← deduction]
  let D := ((Γ ⊓ (s ∈ᴮ d.training)) ⊓ (x ∈ᴮ d.testing)) ⊓ (a ∈ᴮ d.obsCarrier)
  let k := bSet.pair (bSet.pair s x) a
  have hk : D ≤ k ∈ᴮ modelDecisionDomain d := bSet.prod_mem
    (bSet.prod_mem (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right)) inf_le_right
  exact (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
    ((h.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ k))))) hk).trans bv_imp_elim

set_option maxHeartbeats 1800000 in
theorem modelRiskUpper_of_namedJointSuccess_cut {Γ : B} (d : ModelRiskCutNames B)
    {testNull jGraph jNull : bSet B} (t : OmegaScoreIndex B → bSet B)
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) jGraph jNull)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (hTrain : Γ ≤ bSet.is_func d.trainMeasure) (hTest : Γ ≤ bSet.is_func d.testMeasure)
    (arith : NamedUpperGridArithmetic Γ d) (hRats : d.rationals = modelRationalNameCarrier B)
    (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (rule trainBorel threshold : bSet B) (q : ℚ)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNull : Γ ≤ sigmaIdealClosureValue d.trainNull)
    (hRule : Γ ≤ bSet.is_function (modelDecisionDomain d) d.labelCarrier rule)
    (hQ : Γ ≤ bSet.pair (rationalTag q) threshold ∈ᴮ d.ratLess)
    (hCover : ∀ u : bSet B, Γ ⊓ (u ∈ᴮ d.targets) ≤ ⨆ i, u =ᴮ t i)
    (hJoint : ∀ i, Γ ≤ namedJointModelSuccess d rule (t i) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hBound : ∀ i, Γ ≤ checkedCut (1-q) ⊆ᴮ joint.mass (namedJointModelSuccess d rule (t i))) :
    Γ ≤ riskUpperValue d threshold := by
  have hClauses (i : OmegaScoreIndex B) := modelTargetwise_admissible_of_joint_success d train test joint hRect
    hTest hRats arith.reals hLess rule (t i) (hJoint i)
  have hSection := namedTargetCover_all_of_checked t hCover _ (modelSectionAdmissibility_target_ext d rule)
    (fun i => (hClauses i).1)
  have hProbability := namedTargetCover_all_of_checked t hCover _ (modelProbabilityAdmissibility_target_ext d rule)
    (fun i => (hClauses i).2)
  have hAdm : Γ ≤ d.admissible rule :=
    le_inf (modelRuleGraph_of_typed_function d rule hRule) (le_iInf fun t =>
      deduction.mp (le_inf (hSection t) (hProbability t)))
  have hTag : Γ ≤ rationalTag q ∈ᴮ d.rationals := by
    rw [hRats]
    exact le_top.trans (bSet.mem_mk' (modelRationalNameCarrier B) q)
  refine modelRiskUpper_of_checked_noBelow d rule threshold q arith.natZero hTag hQ hAdm ?_
  intro u m hm
  apply namedTargetCover_all_of_checked t hCover _
    (bSet.B_ext_neg (h := modelBelow_target_ext d rule (bSet.of_nat m) (rationalTag q))) _ u
  intro i
  let H := namedJointModelSuccess d rule (t i)
  obtain ⟨f,_,_,hRead,hI⟩ := namedProductBorel_section_integral train test joint hRect hTest H (hJoint i)
  have hRead' (s : bSet B) : (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ (∅ : bSet B))ᶜ ≤
      bSet.pair (namedModelSuccessSection d rule (t i) s) (f.value s) ∈ᴮ d.testMeasure :=
    bSet.mem_congr (bSet.pair_congr (namedJointModelSuccess_section_eq d rule (t i) s
      (inf_le_left.trans inf_le_right)) bSet.bv_refl) bSet.bv_refl (inf_le_left.trans (hRead s))
  have hUp := bSet.bv_rw'' hI ((f.namedIntegral_grid_bounds train.finite train.one m hm).trans inf_le_right)
    bSet.B_ext_subset_left
  exact modelRuleGrid_noBelow_of_high d rule (t i) ∅ trainBorel (joint.mass H) q arith f f train
    hComplete hNull train.finite.empty_mem train.finite.empty hTrain hTest hRead'
    (fun _ => bSet.subset_self) (hBound i) m hm hUp

#print axioms modelRiskUpper_of_namedJointSuccess_cut
end A4CH
