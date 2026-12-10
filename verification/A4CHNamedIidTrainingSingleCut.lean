import A4CHNamedIidTrainingRiskLaws
import A4CHBayesSingleExperiment
import A4CHAtomicAgreementFromBorel

/-! Run the genuine single-task learner against the actual completed iid
laws and the paper's training function-graph encoding. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 2000000 in
theorem NamedIidTrainingRiskLaws.single_cut {G : B} [Nonempty (OmegaScoreIndex B)]
    {X σ graph nulls : bSet B} {μ : NamedProbabilityCutReading G X σ graph nulls} {n : ℕ}
    {names : ModelRiskCutNames B} (K : NamedIidTrainingRiskLaws μ n names)
    (t label : OmegaScoreIndex B → bSet B) (embed default : bSet B)
    (hObs : G ≤ bSet.is_function (bSet.prod K.d.targets (bSet.prod K.d.training K.d.testing)) K.d.obsCarrier K.d.obsGraph)
    (hLab : G ≤ bSet.is_function (bSet.prod K.d.targets (bSet.prod K.d.training K.d.testing)) K.d.labelCarrier K.d.labelGraph)
    (hTarget : ∀ i, G ≤ t i ∈ᴮ K.d.targets)
    (hCover : ∀ u : bSet B, G ⊓ (u ∈ᴮ K.d.targets) ≤ ⨆ i, u =ᴮ t i)
    (hObsAgree : ∀ i j, G ≤ graphAgreementEvent (bSet.prod K.d.training K.d.testing) K.d.obsGraph (t i) (t j) ∈ᴮ
      namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hLabAgree : ∀ i j, G ≤ graphAgreementEvent (bSet.prod K.d.training K.d.testing) K.d.labelGraph (t i) (t j) ∈ᴮ
      namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hConst : ∀ i s, G ⊓ (s ∈ᴮ K.d.training) ≤
      ⨆ a : bSet B, (a ∈ᴮ K.d.obsCarrier) ⊓ atomicFibreObservation K.d (t i) s a)
    (hEmbed : G ≤ bSet.is_func' K.d.testing K.d.labelCarrier embed)
    (hInj : G ≤ bSet.is_inj embed) (hd : G ≤ default ∈ᴮ K.d.labelCarrier)
    (hLabelFunction : ∀ i, G ≤ bSet.is_func (label i))
    (hLabelBorel : ∀ i y, G ⊓ (y ∈ᴮ K.d.labelCarrier) ≤ namedLabelFiber K.d.testing (label i) y ∈ᴮ K.d.testComplete)
    (hLabelEq : ∀ i s, G ⊓ (s ∈ᴮ K.d.training) ≤ ⨅ (x : bSet B) (y : bSet B),
      atomicFibreLabel K.d (t i) s x y ⟹ (bSet.pair x y ∈ᴮ label i)) :
    ∀ Δ : B, Δ ≤ G → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (m : ℕ) (f : Fin (m+1) → OmegaScoreIndex B) (π : RationalPrior (Fin (m+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation
          (bSet.prod K.d.training K.d.testing) K.d.obsGraph K.d.labelGraph (fun i => t (f i)) K.joint.mass π) →
      Δ ≤ riskUpperValue K.d (rationalTag l) := by
  have hAtomicLabelAgree := namedAtomicLabelAgreement_of_productBorel K.d t K.train.finite.sigma
    K.test.finite.sigma hLab hLabAgree
  have hAtomicDefaultAgree (s : bSet B) :=
    namedAtomicDefaultAgreement_of_labelFibres K.d t label default s hLab hTarget hd hLabelFunction
      (fun i => (le_inf le_rfl hd).trans (hLabelBorel i default))
      (le_iInf fun i => hLabelEq i s)
  exact namedBayes_single_of_experiment_Borel K.d t label K.trainGraph K.testGraph K.train K.test K.joint
    K.trainBorel σ (namedTrainingPointAtoms K.d.testing K.testNull) K.testNull embed default n K.rect
    hObs hLab hTarget hCover hObsAgree hLabAgree hConst K.arithmetic K.rationals K.real_order K.rational_order
    K.train_completion K.test_completion K.train_borel K.train_ideal K.train_null_measured K.test_ideal
    K.test_null_measured K.train_singleton K.training_functional K.test_ideal K.test_null_empty K.test_singleton_null
    K.null_marginal K.diffuse_live hEmbed hInj hd hLabelFunction hLabelBorel hLabelEq hAtomicLabelAgree hAtomicDefaultAgree

#print axioms NamedIidTrainingRiskLaws.single_cut

end A4CH
