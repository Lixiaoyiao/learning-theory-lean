import A4CHBayesMixedAdmissibilityPlumbing
import A4CHNamedProductNullSections
import A4CHNamedProductFubiniRiskPort
import A4CHBayesMixedRiskUpper

/-! The mixed Bayes learner's actual upper risk formula follows from
verified local selector coverage and diffuse patches. All success
sublevels and grid integrals come from the genuine product law. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 3300000 in
theorem modelRiskUpper_namedBayesMixed_of_BorelZero_and_patches {Γ : B} (d : ModelRiskCutNames B)
    {graph jointNull testNull : bSet B} {a : ℚ} {t : OmegaScoreIndex B → bSet B}
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (νGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) graph jointNull)
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a)
    (At atomic : bSet B) (fallback : bSet B → bSet B)
    (trainBorel testBorel threshold : bSet B) (q : ℚ) (hq : 2*(1-a) ≤ q)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete μ.mass ν.mass ρ.mass)
    (hF : Γ ≤ ⨅ k : bSet B, (k ∈ᴮ modelDecisionDomain d) ⟹ (fallback k ∈ᴮ d.labelCarrier))
    (hf : ∀ x y, (x =ᴮ y) ≤ fallback x =ᴮ fallback y)
    (hA : Γ ≤ bSet.is_func atomic)
    (hATotal : Γ ≤ ⨅ k : bSet B, ((k ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At k) ⟹
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair k y ∈ᴮ atomic))
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hCover : ∀ u : bSet B, Γ ⊓ (u ∈ᴮ d.targets) ≤ ⨆ i, u =ᴮ t i)
    (arith : NamedUpperGridArithmetic Γ d) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hTrain : Γ ≤ bSet.is_func d.trainMeasure)
    (hTrainComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hTestComplete : d.testComplete = namedCompletedFamily d.testing testBorel testNull)
    (hTrainBorel : Γ ≤ sigmaFamilyValue d.training trainBorel)
    (hTrainNull : Γ ≤ sigmaIdealClosureValue d.trainNull) (hTrainNullMeas : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hTestIdeal : Γ ≤ sigmaIdealClosureValue testNull) (hTestNullMeas : Γ ≤ testNull ⊆ᴮ d.testComplete)
    (hBad : ∀ i, (Γ ≤ namedBayesPrefixBad P i ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) ∧
      (Γ ≤ ρ.mass (namedBayesPrefixBad P i) =ᴮ checkedCut 0))
    (hAtoms : Γ ≤ At ⊆ᴮ d.training) (hCount : Γ ≤ bSet.injects_into At bSet.omega)
    (hSingleton : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ trainBorel))
    (hRat : d.rationals = modelRationalNameCarrier B)
    (hThreshold : Γ ≤ bSet.pair (rationalTag q) threshold ∈ᴮ d.ratLess)
    (hAtomic : ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
      ((namedModelSuccessSection d atomic (t i) s ∈ᴮ d.testComplete) ⊓
        ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
          (namedRelativeComplement (namedRelationSection d.testing (P.score.layers i).support s)
            (namedModelSuccessSection d atomic (t i) s) ⊆ᴮ F))))
    (hDiffuse : ∀ i, ∃ E : bSet B, (Γ ≤ E ∈ᴮ d.trainNull) ∧
      Γ ≤ ⨅ s : bSet B, (((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At)ᶜ) ⊓ (s ∈ᴮ E)ᶜ) ⟹
        ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ namedAgreesOff
          (namedModelSuccessSection d (namedBayesPrefixRule P fallback) (t i) s)
          (namedRelationSection d.testing (P.score.layers i).support s) F) :
    Γ ≤ riskUpperValue d threshold := by
  let diffuse := namedBayesPrefixRule P fallback
  let rule := modelMixedRule d At atomic diffuse
  let σ := namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete
  have hTest := νGraph.function.trans (inf_le_left.trans inf_le_left)
  have hFubini (H : bSet B) (hH : Γ ≤ H ∈ᴮ σ) :=
    namedProductBorel_section_integral μ ν ρ hRect hTest H hH
  have hProductSections (H : bSet B) (hH : Γ ≤ H ∈ᴮ σ) :
      ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤ namedRelationSection d.testing H s ∈ᴮ d.testComplete := by
    obtain ⟨_,hSec,_,_,_⟩ := hFubini H hH
    exact hSec
  have hProductSublevels (H : bSet B) (hH : Γ ≤ H ∈ᴮ σ) : Γ ≤ namedProxyProbabilitySublevels d H := by
    obtain ⟨f,_,_,hRead,_⟩ := hFubini H hH
    exact namedProxyProbabilitySublevels_of_score d H f μ.finite.sigma hRat arith.reals hLess hTest hRead
  have hUpper : namedProductUpperFubini (Γ := Γ) (d := d) (σ := σ) ρ.mass μ.mass := by
    apply namedProductUpperFubini_of_section_integrals d μ.finite μ.one hTest
    intro H hH
    obtain ⟨f,_,_,hRead,hI⟩ := hFubini H hH
    exact ⟨f,hRead,hI⟩
  have hLaw := namedTestMeasureNullInvariant_of_probability d νGraph ν hTestNullMeas
  have hClauses (i : OmegaScoreIndex B) :
      (Γ ≤ sectionAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (t i)
        d.training d.testing d.trainNull d.testComplete) ∧
      (Γ ≤ probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (t i)
        d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess) := by
    let H := (P.score.layers i).support
    have hH : Γ ≤ H ∈ᴮ σ := (P.score.layers i).support_measurable ρ.finite.sigma
    obtain ⟨E,hE,hDiff⟩ := hDiffuse i
    have hAtom : Γ ≤ ⨅ s : bSet B, ((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At)) ⟹
      (namedModelSuccessSection d atomic (t i) s ∈ᴮ d.testComplete) := by
      apply le_iInf
      intro s
      rw [← deduction,← inf_assoc]
      exact (hAtomic i s).trans inf_le_left
    have hSec : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹
        (namedRelationSection d.testing H s ∈ᴮ d.testComplete) :=
      le_iInf fun s => deduction.mp (hProductSections H hH s)
    exact modelMixedRule_targetwise_admissible d At atomic diffuse (t i) H E trainBorel testBorel testNull
      hTestComplete hTrainComplete hTestIdeal hTrainNull hTrainBorel hAtoms hCount hSingleton hLaw
      (hProductSublevels H hH) hSec hE hAtom hDiff
  have hSection := namedTargetCover_all_of_checked t hCover _ (modelSectionAdmissibility_target_ext d rule)
    (fun i => (hClauses i).1)
  have hProbability := namedTargetCover_all_of_checked t hCover _ (modelProbabilityAdmissibility_target_ext d rule)
    (fun i => (hClauses i).2)
  have hQ (q : ℚ) : Γ ≤ rationalTag q ∈ᴮ d.rationals := by
    rw [hRat]
    exact le_top.trans (bSet.mem_mk' (modelRationalNameCarrier B) q)
  exact modelRiskUpper_namedBayesMixed_of_BorelZero d ρ P μ νGraph ν At atomic fallback trainBorel threshold q hq hF hf hA hATotal
    hObs hLab hTarget hCover arith hLess hTrain hTrainComplete hTrainNull hTrainNullMeas hBad
    hQ hThreshold hSection hProbability (fun i s => (hAtomic i s).trans inf_le_right)
    hProductSections hProductSublevels hUpper

theorem modelRiskUpper_namedBayesMixed_of_patches {Γ : B} (d : ModelRiskCutNames B)
    {graph jointNull testNull : bSet B} {a : ℚ} {t : OmegaScoreIndex B → bSet B}
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (νGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) graph jointNull)
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a)
    (At atomic : bSet B) (fallback : bSet B → bSet B)
    (trainBorel testBorel threshold : bSet B) (q : ℚ) (hq : 2*(1-a) ≤ q)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete μ.mass ν.mass ρ.mass)
    (hF : Γ ≤ ⨅ k : bSet B, (k ∈ᴮ modelDecisionDomain d) ⟹ (fallback k ∈ᴮ d.labelCarrier))
    (hf : ∀ x y, (x =ᴮ y) ≤ fallback x =ᴮ fallback y)
    (hA : Γ ≤ bSet.is_func atomic)
    (hATotal : Γ ≤ ⨅ k : bSet B, ((k ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At k) ⟹
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair k y ∈ᴮ atomic))
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hCover : ∀ u : bSet B, Γ ⊓ (u ∈ᴮ d.targets) ≤ ⨆ i, u =ᴮ t i)
    (arith : NamedUpperGridArithmetic Γ d) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hTrain : Γ ≤ bSet.is_func d.trainMeasure)
    (hTrainComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hTestComplete : d.testComplete = namedCompletedFamily d.testing testBorel testNull)
    (hTrainBorel : Γ ≤ sigmaFamilyValue d.training trainBorel)
    (hTrainNull : Γ ≤ sigmaIdealClosureValue d.trainNull) (hTrainNullMeas : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hTestIdeal : Γ ≤ sigmaIdealClosureValue testNull) (hTestNullMeas : Γ ≤ testNull ⊆ᴮ d.testComplete)
    (hJointNull : Γ ≤ sigmaIdealClosureValue jointNull)
    (hJointNullMeas : Γ ≤ jointNull ⊆ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hAtoms : Γ ≤ At ⊆ᴮ d.training) (hCount : Γ ≤ bSet.injects_into At bSet.omega)
    (hSingleton : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ trainBorel))
    (hRat : d.rationals = modelRationalNameCarrier B)
    (hThreshold : Γ ≤ bSet.pair (rationalTag q) threshold ∈ᴮ d.ratLess)
    (hAtomic : ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
      ((namedModelSuccessSection d atomic (t i) s ∈ᴮ d.testComplete) ⊓
        ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
          (namedRelativeComplement (namedRelationSection d.testing (P.score.layers i).support s)
            (namedModelSuccessSection d atomic (t i) s) ⊆ᴮ F))))
    (hDiffuse : ∀ i, ∃ E : bSet B, (Γ ≤ E ∈ᴮ d.trainNull) ∧
      Γ ≤ ⨅ s : bSet B, (((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At)ᶜ) ⊓ (s ∈ᴮ E)ᶜ) ⟹
        ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ namedAgreesOff
          (namedModelSuccessSection d (namedBayesPrefixRule P fallback) (t i) s)
          (namedRelationSection d.testing (P.score.layers i).support s) F) :
    Γ ≤ riskUpperValue d threshold := by
  have hBad (i : OmegaScoreIndex B) :
      (Γ ≤ namedBayesPrefixBad P i ∈ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) ∧
      (Γ ≤ ρ.mass (namedBayesPrefixBad P i) =ᴮ checkedCut 0) := by
    have hN := namedBayesPrefixBad_null P hJointNull i
    have hB := bSet.mem_of_mem_subset hJointNullMeas hN
    exact ⟨hB,(le_inf (le_inf le_rfl hB) hN).trans (le_bihimp_iff.mp (ρ.null_iff _)).1⟩
  exact modelRiskUpper_namedBayesMixed_of_BorelZero_and_patches d μ νGraph ν ρ P At atomic fallback
    trainBorel testBorel threshold q hq hRect hF hf hA hATotal hObs hLab hTarget hCover arith hLess
    hTrain hTrainComplete hTestComplete hTrainBorel hTrainNull hTrainNullMeas hTestIdeal hTestNullMeas
    hBad hAtoms hCount hSingleton hRat hThreshold hAtomic hDiffuse

#print axioms modelRiskUpper_namedBayesMixed_of_patches
end A4CH
