import A4CHNamedAdmissibleBayesMesh

/-! Lower risk in the actual test-first experiment from a finite Bayes
prior certificate, with scores supplied by admissibility itself. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

set_option maxHeartbeats 1600000 in
/-- A certified finite Bayes cap in a genuine named product experiment
forces the literal uniform risk lower cut for its admissible rules. -/
theorem riskLowerValue_of_actualNamedFinitePriorBayes {Γ : B}
    (d : ModelRiskCutNames B) (t : Θ → bSet B) (π : RationalPrior Θ)
    {testNull jointGraph jointNull : bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (trainBorel : bSet B)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNull : Γ ≤ A4CodedNull.sigmaIdealClosureValue d.trainNull)
    (hNulls : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hR : d.reals = roundedCutCarrier B) (hRealLess : d.realRatLess = modelRealRationalLessGraph B)
    (hRat : ∀ q : ℚ, Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hProbFn : Γ ≤ bSet.is_function d.testComplete (roundedCutCarrier B) d.testMeasure)
    (hObs : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTar : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hBorel : ∀ p : BayesPattern Θ, Γ ≤
      namedBayesPattern (bSet.prod d.training d.testing) d.obsGraph d.labelGraph t p ∈ᴮ
        namedProductBorel d.training d.testing d.trainComplete d.testComplete)
    (β u : ℚ) (hStrict : u < 1-β)
    (hCap : Γ ≤ namedFinitePriorBayesExpectation
      (bSet.prod d.training d.testing) d.obsGraph d.labelGraph t joint.mass π ⊆ᴮ checkedCut β)
    (hFloor : d.floor = modelFloorGraph B)
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hAdd : d.addWeight = modelWeightedAddGraph B) (hCmp : d.gridLess = modelGridLessGraph B)
    (hOrder : ∀ j m : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) = if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hLess : ∀ q : ℚ, u < q → Γ ≤ bSet.pair (rationalTag u) (rationalTag q) ∈ᴮ d.ratLess) :
    Γ ≤ riskLowerValue d (rationalTag u) := by
  let mass (p : BayesPattern Θ) :=
    joint.mass (namedBayesPattern (bSet.prod d.training d.testing) d.obsGraph d.labelGraph t p)
  have hScores (rule : bSet B) (m : ℕ) (hm : 0 < m) :
      Nonempty (NamedRuleBayesMesh (Γ ⊓ d.admissible rule) d rule t π (bayesPatternWeight π) train.mass m mass) := by
    let D := Γ ⊓ d.admissible rule
    have hD : D ≤ Γ := inf_le_left
    have hRect' : NamedRectangleProductLaw D d.trainComplete d.testComplete
        (train.on hD).mass (test.on hD).mass (joint.on hD).mass :=
      fun A C => (inf_le_inf_right _ (inf_le_inf_right _ hD)).trans (hRect A C)
    exact namedRuleBayesMesh_of_admissible d rule t π m hm (train.on hD) (test.on hD) (joint.on hD)
      hRect' (hD.trans hNull) (hD.trans hNulls) hR hRealLess (fun q => hD.trans (hRat q)) (hD.trans hProbFn)
      (hD.trans hObs) (hD.trans hLab) (fun i => hD.trans (hTar i)) (fun p => hD.trans (hBorel p)) inf_le_right
  exact riskLowerValue_of_namedFinitePriorBayes d t π (bayesPatternWeight π) (bayesPatternWeight_nonnegative π) hTar
    train.finite train.one trainBorel hComplete hNull hFloor hR (hProbFn.trans (inf_le_left.trans inf_le_left))
    train.lookup β u hStrict mass hCap hScores hNatZero hRealZero hAdd hCmp hOrder hSucc hRat hLess

#print axioms riskLowerValue_of_actualNamedFinitePriorBayes

end A4CH
