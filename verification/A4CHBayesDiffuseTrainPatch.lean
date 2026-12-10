import A4CHNamedProductNullSections
import A4CHBayesDiffuseFallbackPatch

/-! Choose the common train-null exception for one coherent Bayes
target and read the actual test-section patch on all diffuse records. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1600000 in
theorem exists_namedBayesDiffuse_trainPatch_of_BorelZero {Γ : B} (d : ModelRiskCutNames B)
    {graph testNull jointNull : bSet B} {a : ℚ} {t : OmegaScoreIndex B → bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) graph jointNull)
    (P : NamedBayesScorePackage joint d.obsGraph d.labelGraph t a)
    (fallback : bSet B → bSet B) (i : OmegaScoreIndex B)
    (trainAtoms inputAtoms embed label default : bSet B) (n : ℕ)
    (ht : Γ ≤ t i ∈ᴮ d.targets)
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTest : Γ ≤ bSet.is_func d.testMeasure)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (hBadBorel : Γ ≤ namedBayesPrefixBad P i ∈ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hBadZero : Γ ≤ joint.mass (namedBayesPrefixBad P i) =ᴮ checkedCut 0)
    (hTrainIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull) (hTestIdeal : Γ ≤ sigmaIdealClosureValue testNull)
    (hFallback : Γ ≤ ⨅ q : bSet B, (q ∈ᴮ modelDecisionDomain d) ⟹ (fallback q ∈ᴮ d.labelCarrier))
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hEmbed : Γ ≤ bSet.is_func' d.testing d.labelCarrier embed) (hDefault : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hFallNull : Γ ≤ namedDiffuseTrainingExceptional d.training d.testing d.labelCarrier inputAtoms embed label testNull n ∈ᴮ d.trainNull)
    (hTraining : ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ bSet.is_func s)
    (hLive : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ trainAtoms)ᶜ ≤ diffuseTrainingValue d.testing inputAtoms s n)
    (hEval : ∀ s x a, Γ ⊓ ((s ∈ᴮ d.training) ⊓ (x ∈ᴮ d.testing) ⊓ (a ∈ᴮ d.obsCarrier)) ≤
      diffuseFallbackValue d.testing inputAtoms embed default s (fallback (bSet.pair (bSet.pair s x) a)) n)
    (hLabel : ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ ⨅ (x : bSet B) (y : bSet B),
      atomicFibreLabel d (t i) s x y ⟹ (bSet.pair x y ∈ᴮ label)) :
    ∃ E : bSet B, (Γ ≤ E ∈ᴮ d.trainNull) ∧
      Γ ≤ ⨅ s : bSet B, (((s ∈ᴮ d.training) ⊓ (s ∈ᴮ trainAtoms)ᶜ) ⊓ (s ∈ᴮ E)ᶜ) ⟹
        ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓
          namedAgreesOff (namedModelSuccessSection d (namedBayesPrefixRule P fallback) (t i) s)
            (namedRelationSection d.testing (P.score.layers i).support s) F := by
  obtain ⟨Z,hZ,hBad⟩ := namedProductBorel_massZero_testSections train test joint hRect hTest _ hBadBorel hBadZero
  let W := namedDiffuseTrainingExceptional d.training d.testing d.labelCarrier inputAtoms embed label testNull n
  let E := namedUnion₂ Z W
  refine ⟨E,namedUnion₂_null hTrainIdeal hZ hFallNull,?_⟩
  apply le_iInf
  intro s
  rw [← deduction]
  let D := Γ ⊓ (((s ∈ᴮ d.training) ⊓ (s ∈ᴮ trainAtoms)ᶜ) ⊓ (s ∈ᴮ E)ᶜ)
  have hDG : D ≤ Γ := inf_le_left
  have hDS : D ≤ s ∈ᴮ d.training := inf_le_right.trans (inf_le_left.trans inf_le_left)
  have hAt : D ≤ (s ∈ᴮ trainAtoms)ᶜ := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hOff : D ≤ (s ∈ᴮ Z)ᶜ ⊓ (s ∈ᴮ W)ᶜ := by
    rw [← compl_sup,← namedUnion₂_mem]
    exact inf_le_right.trans inf_le_right
  apply namedBayesPrefix_diffusePatch_of_fallback d P fallback i s inputAtoms embed label default testNull n
    hDS (hDG.trans ht) (hDG.trans hObs) (hDG.trans hLab) (hDG.trans hFallback) hf (hDG.trans hTestIdeal)
    ((le_inf (le_inf hDG hDS) (hOff.trans inf_le_left)).trans (hBad s))
    ((le_inf hDG hDS).trans (hTraining s)) (hDG.trans hEmbed) (hDG.trans hDefault)
    ((le_inf (le_inf hDG hDS) hAt).trans (hLive s)) (hOff.trans inf_le_right) ?_
    ((le_inf hDG hDS).trans (hLabel s))
  apply le_iInf
  intro x
  apply le_iInf
  intro b
  rw [← deduction]
  let K := D ⊓ ((x ∈ᴮ d.testing) ⊓ (b ∈ᴮ d.obsCarrier))
  let q := bSet.pair (bSet.pair s x) b
  have hK : K ≤ Γ := inf_le_left.trans hDG
  have hKS : K ≤ s ∈ᴮ d.training := inf_le_left.trans hDS
  have hx : K ≤ x ∈ᴮ d.testing := inf_le_right.trans inf_le_left
  have hb : K ≤ b ∈ᴮ d.obsCarrier := inf_le_right.trans inf_le_right
  have hKey : K ≤ q ∈ᴮ modelDecisionDomain d := bSet.prod_mem (bSet.prod_mem hKS hx) hb
  exact le_inf ((le_inf (hK.trans (hFallback.trans (iInf_le _ q))) hKey).trans bv_imp_elim)
    ((le_inf hK (le_inf (le_inf hKS hx) hb)).trans (hEval s x b))

theorem exists_namedBayesDiffuse_trainPatch {Γ : B} (d : ModelRiskCutNames B)
    {graph testNull jointNull : bSet B} {a : ℚ} {t : OmegaScoreIndex B → bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) graph jointNull)
    (P : NamedBayesScorePackage joint d.obsGraph d.labelGraph t a)
    (fallback : bSet B → bSet B) (i : OmegaScoreIndex B)
    (trainAtoms inputAtoms embed label default : bSet B) (n : ℕ)
    (ht : Γ ≤ t i ∈ᴮ d.targets)
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTest : Γ ≤ bSet.is_func d.testMeasure)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (hJointIdeal : Γ ≤ sigmaIdealClosureValue jointNull)
    (hJointNulls : Γ ≤ jointNull ⊆ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hTrainIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull) (hTestIdeal : Γ ≤ sigmaIdealClosureValue testNull)
    (hFallback : Γ ≤ ⨅ q : bSet B, (q ∈ᴮ modelDecisionDomain d) ⟹ (fallback q ∈ᴮ d.labelCarrier))
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hEmbed : Γ ≤ bSet.is_func' d.testing d.labelCarrier embed) (hDefault : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hFallNull : Γ ≤ namedDiffuseTrainingExceptional d.training d.testing d.labelCarrier inputAtoms embed label testNull n ∈ᴮ d.trainNull)
    (hTraining : ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ bSet.is_func s)
    (hLive : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ trainAtoms)ᶜ ≤ diffuseTrainingValue d.testing inputAtoms s n)
    (hEval : ∀ s x a, Γ ⊓ ((s ∈ᴮ d.training) ⊓ (x ∈ᴮ d.testing) ⊓ (a ∈ᴮ d.obsCarrier)) ≤
      diffuseFallbackValue d.testing inputAtoms embed default s (fallback (bSet.pair (bSet.pair s x) a)) n)
    (hLabel : ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ ⨅ (x : bSet B) (y : bSet B),
      atomicFibreLabel d (t i) s x y ⟹ (bSet.pair x y ∈ᴮ label)) :
    ∃ E : bSet B, (Γ ≤ E ∈ᴮ d.trainNull) ∧
      Γ ≤ ⨅ s : bSet B, (((s ∈ᴮ d.training) ⊓ (s ∈ᴮ trainAtoms)ᶜ) ⊓ (s ∈ᴮ E)ᶜ) ⟹
        ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓
          namedAgreesOff (namedModelSuccessSection d (namedBayesPrefixRule P fallback) (t i) s)
            (namedRelationSection d.testing (P.score.layers i).support s) F := by
  have hBad := namedBayesPrefixBad_null P hJointIdeal i
  have hBorel := bSet.mem_of_mem_subset hJointNulls hBad
  exact exists_namedBayesDiffuse_trainPatch_of_BorelZero d train test joint P fallback i trainAtoms inputAtoms embed label default n
    ht hObs hLab hTest hRect hBorel ((le_inf (le_inf le_rfl hBorel) hBad).trans (le_bihimp_iff.mp (joint.null_iff _)).1)
    hTrainIdeal hTestIdeal hFallback hf hEmbed hDefault hFallNull hTraining hLive hEval hLabel

#print axioms exists_namedBayesDiffuse_trainPatch
end A4CH
