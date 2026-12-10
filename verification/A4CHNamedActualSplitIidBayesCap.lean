import A4CHNamedIidSplitBayesCap
import A4CHNamedActualBayesRiskLower
import A4CHNamedProductLawRestrict

/-! The literal iid test-first risk lower cut on the actual separately
grouped training and test tuple experiment. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

set_option maxHeartbeats 1700000 in
/-- The finite prior Bayes power cap with the actual completed train
and test measures, using their agreement with the iid Borel laws. -/
theorem actualNamedSplitIidBayesCap {Γ : B}
    (r : ℕ) (d : ModelRiskCutNames B) (t : Θ → bSet B) (π : RationalPrior Θ)
    {S X σ τ ξ₁ obs₁ lab₁ : bSet B}
    {μ ν base tr te : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ S σ μ) (hν : NamedFiniteCutLaw Γ X τ ν)
    (hBase : NamedFiniteCutLaw Γ (bSet.prod S X) ξ₁ base)
    (htr : NamedFiniteCutLaw Γ (namedIidCarrier r S) (namedIidCylinderSigma r (namedIidCarrier r S) σ) tr)
    (hte : NamedFiniteCutLaw Γ (namedIidCarrier r X) (namedIidCylinderSigma r (namedIidCarrier r X) τ) te)
    (hTr : NamedIidCylinderLaw Γ r (namedIidCarrier r S) σ μ tr)
    (hTe : NamedIidCylinderLaw Γ r (namedIidCarrier r X) τ ν te)
    (hBaseRect : NamedRectangleProductLaw Γ σ τ μ ν base)
    (hTrain : d.training = namedIidCarrier r S) (hTest : d.testing = namedIidCarrier r X)
    {testNull jointGraph jointNull : bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (hTrainComplete : Γ ≤ namedIidCylinderSigma r (namedIidCarrier r S) σ ⊆ᴮ d.trainComplete)
    (hTestComplete : Γ ≤ namedIidCylinderSigma r (namedIidCarrier r X) τ ⊆ᴮ d.testComplete)
    (hTrainMass : ∀ U, Γ ⊓ (U ∈ᴮ namedIidCylinderSigma r (namedIidCarrier r S) σ) ≤ tr U =ᴮ train.mass U)
    (hTestMass : ∀ U, Γ ⊓ (U ∈ᴮ namedIidCylinderSigma r (namedIidCarrier r X) τ) ≤ te U =ᴮ test.mass U)
    (A C : BayesPattern Θ → bSet B)
    (hA : ∀ p, Γ ≤ A p ∈ᴮ σ) (hC : ∀ p, Γ ≤ C p ∈ᴮ τ)
    (hFactors : ∀ p, Γ ≤ namedBayesPattern (bSet.prod S X) obs₁ lab₁ t p =ᴮ bSet.prod (A p) (C p))
    (hBorel₁ : ∀ p, Γ ≤ namedBayesPattern (bSet.prod S X) obs₁ lab₁ t p ∈ᴮ ξ₁)
    (hRead : HasNamedIidSplitPatternReadings Γ r (namedSplitCarrier r S X) d.obsGraph d.labelGraph
      (fun _ => bSet.prod S X) (fun _ => obs₁) (fun _ => lab₁) (fun _ => t))
    (hBorel : ∀ q : BayesPattern (Fin r → Θ), Γ ≤ namedBayesPattern (bSet.prod d.training d.testing)
      d.obsGraph d.labelGraph (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q ∈ᴮ
        namedProductBorel d.training d.testing d.trainComplete d.testComplete)
    (c : ℚ)
    (hSingle : Γ ≤ namedFinitePriorBayesExpectation (bSet.prod S X) obs₁ lab₁ t base π ⊆ᴮ checkedCut c) :
    Γ ≤ finiteWeightedCut (bayesPatternWeight (π.iid r)) (fun q => joint.mass
      (namedBayesPattern (bSet.prod d.training d.testing) d.obsGraph d.labelGraph
        (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q)) ⊆ᴮ checkedCut (c^r) := by
  let Z := bSet.prod d.training d.testing
  let ρ := namedProductBorel d.training d.testing d.trainComplete d.testComplete
  let targets (θ : Fin r → Θ) := atomicTupleName r (fun i => t (θ i))
  have hZ : Z = namedSplitCarrier r S X := congrArg₂ bSet.prod hTrain hTest
  have hLaw : NamedFiniteCutLaw Γ (namedSplitCarrier r S X) ρ joint.mass :=
    (congrArg (fun W : bSet B => NamedFiniteCutLaw Γ W ρ joint.mass) hZ).mp joint.finite
  have hB (q : BayesPattern (Fin r → Θ)) : Γ ≤ namedBayesPattern (namedSplitCarrier r S X)
      d.obsGraph d.labelGraph targets q ∈ᴮ ρ :=
    (hBorel q).trans_eq (congrArg (fun W : bSet B => namedBayesPattern W d.obsGraph d.labelGraph targets q ∈ᴮ ρ) hZ)
  have hRectBorel : NamedRectangleProductLaw Γ (namedIidCylinderSigma r (namedIidCarrier r S) σ)
      (namedIidCylinderSigma r (namedIidCarrier r X) τ) tr te joint.mass :=
    namedRectangleProductLaw_restrict_values hRect hTrainComplete hTestComplete hTrainMass hTestMass
  let weighted (W : bSet B) := finiteWeightedCut (bayesPatternWeight (π.iid r))
    (fun q => joint.mass (namedBayesPattern W d.obsGraph d.labelGraph targets q))
  have hCapSplit : Γ ≤ weighted (namedSplitCarrier r S X) ⊆ᴮ checkedCut (c^r) :=
    namedSplitIidBayesExpectation_cap r π obs₁ lab₁ d.obsGraph d.labelGraph t hμ hν hBase htr hte hLaw
      hTr hTe hBaseRect hRectBorel A C hA hC hFactors hBorel₁ hB hRead hSingle
  have hCap : Γ ≤ weighted Z ⊆ᴮ checkedCut (c^r) :=
    hCapSplit.trans_eq (congrArg (fun W : bSet B => weighted W ⊆ᴮ checkedCut (c^r)) hZ.symm)
  exact hCap

#print axioms actualNamedSplitIidBayesCap

end A4CH
