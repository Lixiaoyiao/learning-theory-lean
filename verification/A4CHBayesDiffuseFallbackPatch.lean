import A4CHBayesDiffusePatch

/-! The fallback is the named image of the first nonatomic training
coordinate. Its already checked null-label theorem supplies the second
exception in the genuine Bayes prefix patch. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedBayesPrefix_diffusePatch_of_fallback {G D : B} (d : ModelRiskCutNames B)
    {σ graph jointNull : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    {ρ : NamedProbabilityCutReading G (bSet.prod d.training d.testing) σ graph jointNull}
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (fallback : bSet B → bSet B) (i : OmegaScoreIndex B)
    (s At embed label default N : bSet B) (n : ℕ)
    (hs : D ≤ s ∈ᴮ d.training) (ht : D ≤ t i ∈ᴮ d.targets)
    (hObs : D ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : D ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hFallback : D ≤ ⨅ q : bSet B, (q ∈ᴮ modelDecisionDomain d) ⟹ (fallback q ∈ᴮ d.labelCarrier))
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hN : D ≤ sigmaIdealClosureValue N)
    (hBad : D ≤ namedRelationSection d.testing (namedBayesPrefixBad P i) s ∈ᴮ N)
    (hTrain : D ≤ bSet.is_func s) (hEmbed : D ≤ bSet.is_func' d.testing d.labelCarrier embed)
    (hDefault : D ≤ default ∈ᴮ d.labelCarrier)
    (hLive : D ≤ diffuseTrainingValue d.testing At s n)
    (hOff : D ≤ (s ∈ᴮ namedDiffuseTrainingExceptional d.training d.testing d.labelCarrier At embed label N n)ᶜ)
    (hEval : D ≤ ⨅ (x : bSet B) (a : bSet B), ((x ∈ᴮ d.testing) ⊓ (a ∈ᴮ d.obsCarrier)) ⟹
      ((fallback (bSet.pair (bSet.pair s x) a) ∈ᴮ d.labelCarrier) ⊓
        diffuseFallbackValue d.testing At embed default s (fallback (bSet.pair (bSet.pair s x) a)) n))
    (hLabel : D ≤ ⨅ (x : bSet B) (y : bSet B),
      atomicFibreLabel d (t i) s x y ⟹ (bSet.pair x y ∈ᴮ label)) :
    D ≤ ⨆ E : bSet B, (E ∈ᴮ N) ⊓ namedAgreesOff
      (namedModelSuccessSection d (namedBayesPrefixRule P fallback) (t i) s)
      (namedRelationSection d.testing (P.score.layers i).support s) E := by
  obtain ⟨F,hF,hWrong⟩ := namedDiffuseDecisionFallback_wrong_off_testNull n fallback hN
    hTrain hEmbed hDefault hs hLive hOff hEval
  apply namedBayesPrefix_testNull_patch d P fallback i s F N hs ht hObs hLab hFallback hf hN hF hBad
  apply le_iInf
  intro x
  apply le_iInf
  intro a
  apply le_iInf
  intro y
  rw [← deduction]
  let W := ((((x ∈ᴮ d.testing) ⊓ (a ∈ᴮ d.obsCarrier)) ⊓ atomicFibreObs d (t i) s x a) ⊓
    atomicFibreLabel d (t i) s x y) ⊓ (x ∈ᴮ F)ᶜ
  let K := D ⊓ W
  have hSig : K ≤ atomicFibreLabel d (t i) s x y := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hTrue : K ≤ bSet.pair x y ∈ᴮ label :=
    (le_inf (inf_le_left.trans ((hLabel.trans (iInf_le _ x)).trans (iInf_le _ y))) hSig).trans bv_imp_elim
  have hH := ((hWrong.trans (iInf_le _ x)).trans (iInf_le _ a)).trans (iInf_le _ y)
  exact (le_inf (inf_le_left.trans hH) (le_inf (le_inf
    (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))) hTrue)
    (inf_le_right.trans inf_le_right))).trans bv_imp_elim

#print axioms namedBayesPrefix_diffusePatch_of_fallback

end A4CH
