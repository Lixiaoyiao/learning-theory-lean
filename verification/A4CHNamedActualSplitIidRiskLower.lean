import A4CHNamedActualSplitIidBayesCap
import A4CHNamedActualBayesRiskLower
import A4CHNamedProductLawRestrict

/-! The literal iid test-first risk lower cut on the actual separately
grouped training and test tuple experiment. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

private abbrev splitPatternFintype (r : ℕ) (h : DecidableEq (Fin r → Θ)) : Fintype (BayesPattern (Fin r → Θ)) :=
  let row := @Pi.instFintype (Fin r → Θ) (fun _ => Bool) h inferInstance (fun _ => Bool.fintype)
  let table := @Pi.instFintype (Fin r → Θ) (fun _ => (Fin r → Θ) → Bool) h inferInstance (fun _ => row)
  @instFintypeProd _ _ table table

private theorem finiteWeightedCut_irrel {P : Type} (u v : Fintype P) (w : P → ℚ) (C : P → bSet B) :
    @finiteWeightedCut B _ P u w C = @finiteWeightedCut B _ P v w C :=
  congrArg (fun F => @finiteWeightedCut B _ P F w C) (Subsingleton.elim u v)

set_option maxHeartbeats 2600000 in
/-- The exact Bayes power cap forces the literal lower risk of the
actual split iid experiment. The only rule-side inputs are the named
admissibility definition and the law of the experiment itself. -/
theorem riskLowerValue_of_actualNamedSplitIidFinitePrior {Γ : B}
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
    (c u : ℚ) (hStrict : u < 1-c^r)
    (hSingle : Γ ≤ namedFinitePriorBayesExpectation (bSet.prod S X) obs₁ lab₁ t base π ⊆ᴮ checkedCut c)
    (trainBorel : bSet B)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNull : Γ ≤ A4CodedNull.sigmaIdealClosureValue d.trainNull)
    (hNulls : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hR : d.reals = roundedCutCarrier B) (hRealLess : d.realRatLess = modelRealRationalLessGraph B)
    (hRat : ∀ q : ℚ, Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hProbFn : Γ ≤ bSet.is_function d.testComplete (roundedCutCarrier B) d.testMeasure)
    (hObs : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTar : ∀ θ : Fin r → Θ, Γ ≤ atomicTupleName r (fun i => t (θ i)) ∈ᴮ d.targets)
    (hBorel : ∀ q : BayesPattern (Fin r → Θ), Γ ≤ namedBayesPattern (bSet.prod d.training d.testing)
      d.obsGraph d.labelGraph (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q ∈ᴮ
        namedProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hFloor : d.floor = modelFloorGraph B)
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hAdd : d.addWeight = modelWeightedAddGraph B) (hCmp : d.gridLess = modelGridLessGraph B)
    (hOrder : ∀ j m : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) = if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hLess : ∀ q : ℚ, u < q → Γ ≤ bSet.pair (rationalTag u) (rationalTag q) ∈ᴮ d.ratLess) :
    Γ ≤ riskLowerValue d (rationalTag u) := by
  let targets (θ : Fin r → Θ) := atomicTupleName r (fun i => t (θ i))
  refine riskLowerValue_of_actualNamedFinitePriorBayes (Θ := Fin r → Θ) d targets (π.iid r) train test joint hRect trainBorel
    hComplete hNull hNulls hR hRealLess hRat hProbFn hObs hLab hTar hBorel (c^r) u hStrict ?_
    hFloor hNatZero hRealZero hAdd hCmp hOrder hSucc hLess
  unfold namedFinitePriorBayesExpectation
  have hRaw := actualNamedSplitIidBayesCap r d t π hμ hν hBase htr hte hTr hTe hBaseRect hTrain hTest
    train test joint hRect hTrainComplete hTestComplete hTrainMass hTestMass A C hA hC hFactors hBorel₁
    hRead hBorel c hSingle
  let coord : DecidableEq (Fin r → Θ) :=
    @Fintype.decidablePiFintype (Fin r) (fun _ => Θ) (fun _ => bSet.decidable_eq_𝔹) (Fin.fintype r)
  let F := splitPatternFintype r coord
  let G := splitPatternFintype r (bSet.decidable_eq_𝔹 : DecidableEq (Fin r → Θ))
  let law (q : BayesPattern (Fin r → Θ)) := joint.mass
    (namedBayesPattern (bSet.prod d.training d.testing) d.obsGraph d.labelGraph targets q)
  exact hRaw.trans_eq (congrArg (fun W : bSet B => W ⊆ᴮ checkedCut (c^r))
    (finiteWeightedCut_irrel F G (bayesPatternWeight (π.iid r)) law))

#print axioms riskLowerValue_of_actualNamedSplitIidFinitePrior

end A4CH



