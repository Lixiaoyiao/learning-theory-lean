import A4CHMixedRuleUpperAssembly
import A4CHSectionScoreDomination

/-! Assemble the quantitative upper input from the actual learner
formulas, the high-score support, and null section misses. -/

open A4Borel A4CodedNull A4SectionRisk A4BooleanReal Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1200000 in
/-- The score representations and the common null exception are
constructed from the given sections of the actual named learner. -/
theorem exists_namedRuleTargetUpper_of_sections {Γ : B} (d : ModelRiskCutNames B)
    (rule t H M σ : bSet B) (c : ℚ) {testNull : bSet B} {joint charge : bSet B → bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (testGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (hNulls : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete) (hNullIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull)
    (hM : Γ ≤ M ∈ᴮ d.trainNull) (hRat : ∀ q : ℚ, Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hReal : d.reals = roundedCutCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hSection : Γ ≤ sectionAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainNull d.testComplete)
    (hProbability : Γ ≤ probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess)
    (hHighSection : ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing H s ∈ᴮ d.testComplete)
    (hHighSublevels : Γ ≤ namedProxyProbabilitySublevels d H)
    (hMiss : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ M)ᶜ ≤
      ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
        (namedRelativeComplement (namedRelationSection d.testing H s) (namedModelSuccessSection d rule t s) ⊆ᴮ F)))
    (hJoint : NamedFiniteCutLaw Γ (bSet.prod d.training d.testing) σ joint)
    (hJointOne : Γ ≤ joint (bSet.prod d.training d.testing) =ᴮ checkedCut 1)
    (hCharge : NamedFiniteCutLaw Γ (bSet.prod d.training d.testing) σ charge)
    (hH : Γ ≤ H ∈ᴮ σ)
    (hChargeTotal : Γ ≤ checkedCut c ⊆ᴮ charge (bSet.prod d.training d.testing))
    (hChargeHalf : Γ ≤ charge (namedRelativeComplement (bSet.prod d.training d.testing) H) ⊆ᴮ
      scaleCut (1/2) (joint (namedRelativeComplement (bSet.prod d.training d.testing) H)))
    (hChargeDom : Γ ≤ charge H ⊆ᴮ joint H)
    (hFubini : namedProductUpperFubini (Γ := Γ) (d := d) (σ := σ) joint train.mass) :
    Nonempty (NamedRuleTargetUpper Γ d rule t c) := by
  have hFun := testGraph.function.trans (inf_le_left.trans inf_le_left)
  obtain ⟨N,hN,g,hg⟩ := exists_namedLearnerScore_of_admissibility d rule t test train.finite.sigma
    hNulls hReal hLess hFun hRat hSection hProbability
  obtain ⟨f,hf⟩ := exists_namedHighScore_of_sublevels d H test train.finite.sigma hReal hLess hFun hRat hHighSection hHighSublevels
  let E := namedUnion₂ N M
  have hE : Γ ≤ E ∈ᴮ d.trainNull := namedUnion₂_null hNullIdeal hN hM
  have hE' := bSet.mem_of_mem_subset hNulls hE
  have hZero : Γ ≤ train.mass E =ᴮ checkedCut 0 :=
    (le_inf (le_inf le_rfl hE') hE).trans (le_bihimp_iff.mp (train.null_iff E)).1
  have hG (s : bSet B) : (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ E)ᶜ ≤
      bSet.pair (namedModelSuccessSection d rule t s) (g.value s) ∈ᴮ d.testMeasure := by
    have hB : (s ∈ᴮ E)ᶜ ≤ (s ∈ᴮ N)ᶜ := by rw [namedUnion₂_mem,compl_sup]; exact inf_le_left
    exact (inf_le_inf_left _ hB).trans (hg s)
  have hMiss' (s : bSet B) :
      (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ E)ᶜ ≤
        ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
          (namedRelativeComplement (namedRelationSection d.testing H s) (namedModelSuccessSection d rule t s) ⊆ᴮ F)) := by
    have hB : (s ∈ᴮ E)ᶜ ≤ (s ∈ᴮ M)ᶜ := by rw [namedUnion₂_mem,compl_sup]; exact inf_le_right
    exact (inf_le_inf_left _ hB).trans (hMiss s)
  have hDom := namedSectionScore_le_of_testNull d testGraph test f g hf hG hMiss'
  exact ⟨⟨H,σ,joint,charge,train,f,g,E,hE',hZero,hJoint,hJointOne,hCharge,hH,hf,hG,hDom,hChargeTotal,
    hChargeHalf,hChargeDom,hFubini⟩⟩

#print axioms exists_namedRuleTargetUpper_of_sections

end A4CH
