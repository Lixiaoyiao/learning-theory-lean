import A4CHNamedIidTrainingRiskLaws
import A4CHNamedTrainingTranscriptCountable
import A4CHCountableTranscriptSingle

/-! The countable-label learner uses the actual completed iid
experiment and the actual finite transcript space. -/

open A4BooleanReal A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1200000 in
theorem NamedIidTrainingRiskLaws.single_cut_countable {G : B} [Nonempty (OmegaScoreIndex B)]
    {X σ graph nulls : bSet B} {μ : NamedProbabilityCutReading G X σ graph nulls} {n : ℕ}
    {names : ModelRiskCutNames B} (K : NamedIidTrainingRiskLaws μ n names)
    (t : OmegaScoreIndex B → bSet B) (default : bSet B)
    (hObsCarrier : K.d.obsCarrier = namedIidTrainingTuple K.d.labelCarrier n)
    (hCount : G ≤ bSet.injects_into K.d.labelCarrier bSet.omega)
    (hObs : G ≤ bSet.is_function (bSet.prod K.d.targets (transcriptJoint K.d)) K.d.obsCarrier K.d.obsGraph)
    (hLab : G ≤ bSet.is_function (bSet.prod K.d.targets (transcriptJoint K.d)) K.d.labelCarrier K.d.labelGraph)
    (hTarget : ∀ i, G ≤ t i ∈ᴮ K.d.targets)
    (hCover : ∀ u : bSet B, G ⊓ (u ∈ᴮ K.d.targets) ≤ ⨆ i, u =ᴮ t i)
    (hd : G ≤ default ∈ᴮ K.d.labelCarrier)
    (hObsAgree : ∀ i j, G ≤ graphAgreementEvent (transcriptJoint K.d) K.d.obsGraph (t i) (t j) ∈ᴮ
      namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hLabAgree : ∀ i j, G ≤ graphAgreementEvent (transcriptJoint K.d) K.d.labelGraph (t i) (t j) ∈ᴮ
      namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hObsMeas : ∀ i a, G ⊓ (a ∈ᴮ K.d.obsCarrier) ≤
      namedTranscriptObservedRow K.d (t i) a (transcriptJoint K.d) ∈ᴮ
        namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)
    (hLabelMeas : G ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedAtomicAgreement (transcriptJoint K.d) K.d.labelCarrier (namedTranscriptLabelGraph K.d t) i j ∈ᴮ
        namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete))
    (hDefaultMeas : G ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
      (namedAtomicDefaultAgreement (transcriptJoint K.d) (namedTranscriptLabelGraph K.d t) i default ∈ᴮ
        namedProductBorel K.d.training K.d.testing K.d.trainComplete K.d.testComplete)) :
    ∀ Δ : B, Δ ≤ G → ∀ a c l : ℚ, 0 ≤ a → a < c → c ≤ 1 → 2*(1-a) < l →
      (∀ (m : ℕ) (f : Fin (m+1) → OmegaScoreIndex B) (π : RationalPrior (Fin (m+1))),
        Δ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation
          (transcriptJoint K.d) K.d.obsGraph K.d.labelGraph (fun i => t (f i)) K.joint.mass π) →
      Δ ≤ riskUpperValue K.d (rationalTag l) := by
  have hCountObs : G ≤ bSet.injects_into K.d.obsCarrier bSet.omega := by
    rw [hObsCarrier]
    exact namedIidTrainingTuple_countable_of_labels n hCount
  have hTrain := K.trainGraph.function.trans (inf_le_left.trans inf_le_left)
  have hTest := K.testGraph.function.trans (inf_le_left.trans inf_le_left)
  exact namedBayes_single_of_countable_transcripts K.d t K.train K.test K.joint K.joint_probability K.trainBorel
    default K.rect hTrain hTest hObs hLab hTarget hCover hCountObs hd hObsAgree hLabAgree hObsMeas hLabelMeas hDefaultMeas
    K.arithmetic K.rationals K.real_order K.rational_order K.train_completion K.train_ideal

#print axioms NamedIidTrainingRiskLaws.single_cut_countable

end A4CH
