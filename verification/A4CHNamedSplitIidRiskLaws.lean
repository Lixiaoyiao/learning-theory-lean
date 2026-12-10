import A4CHNamedIidProbability
import A4CHNamedCompletedReferenceLaw
import A4CHAtomicGridUpperArithmetic
import A4CHRealRatLess

/-! Install the completed independent iid training and testing laws in
the actual split test-first risk experiment. -/

open A4BooleanReal A4Borel A4CodedNull A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- All named probability ports of the actual split iid experiment.
The Borel iid laws retain their cylinder identities, and completion
retains their masses on those Borel events. -/
structure NamedSplitIidRiskLaws {G : B} {S X σ τ tg tn xg xn : bSet B}
    (train₁ : NamedProbabilityCutReading G S σ tg tn)
    (test₁ : NamedProbabilityCutReading G X τ xg xn) (r : ℕ) (names : ModelRiskCutNames B) where
  d : ModelRiskCutNames B
  layout : d.training = namedIidCarrier r S ∧ d.testing = namedIidCarrier r X
  readouts : d.obsGraph = names.obsGraph ∧ d.labelGraph = names.labelGraph ∧
    d.obsCarrier = names.obsCarrier ∧ d.labelCarrier = names.labelCarrier ∧ d.targets = names.targets
  trainBorelGraph : bSet B
  trainBorelNull : bSet B
  testBorelGraph : bSet B
  testBorelNull : bSet B
  trainBorel : NamedProbabilityCutReading G (namedIidCarrier r S)
    (namedIidCylinderSigma r (namedIidCarrier r S) σ) trainBorelGraph trainBorelNull
  testBorel : NamedProbabilityCutReading G (namedIidCarrier r X)
    (namedIidCylinderSigma r (namedIidCarrier r X) τ) testBorelGraph testBorelNull
  train_cylinders : NamedIidCylinderLaw G r (namedIidCarrier r S) σ train₁.mass trainBorel.mass
  test_cylinders : NamedIidCylinderLaw G r (namedIidCarrier r X) τ test₁.mass testBorel.mass
  testNull : bSet B
  train : NamedProbabilityCutReading G d.training d.trainComplete d.trainMeasure d.trainNull
  test : NamedProbabilityCutReading G d.testing d.testComplete d.testMeasure testNull
  trainGraph : NamedProbabilityCutGraph G d.training d.trainComplete d.trainMeasure d.trainNull
  testGraph : NamedProbabilityCutGraph G d.testing d.testComplete d.testMeasure testNull
  train_completion : d.trainComplete =
    namedCompletedFamily d.training (namedIidCylinderSigma r (namedIidCarrier r S) σ) d.trainNull
  test_completion : d.testComplete =
    namedCompletedFamily d.testing (namedIidCylinderSigma r (namedIidCarrier r X) τ) testNull
  train_ideal : G ≤ sigmaIdealClosureValue d.trainNull
  test_ideal : G ≤ sigmaIdealClosureValue testNull
  train_null_measured : G ≤ d.trainNull ⊆ᴮ d.trainComplete
  test_null_measured : G ≤ testNull ⊆ᴮ d.testComplete
  train_borel_in_completion : G ≤ namedIidCylinderSigma r (namedIidCarrier r S) σ ⊆ᴮ d.trainComplete
  test_borel_in_completion : G ≤ namedIidCylinderSigma r (namedIidCarrier r X) τ ⊆ᴮ d.testComplete
  train_borel_mass : ∀ U, G ⊓ (U ∈ᴮ namedIidCylinderSigma r (namedIidCarrier r S) σ) ≤ trainBorel.mass U =ᴮ train.mass U
  test_borel_mass : ∀ U, G ⊓ (U ∈ᴮ namedIidCylinderSigma r (namedIidCarrier r X) τ) ≤ testBorel.mass U =ᴮ test.mass U
  jointGraph : bSet B
  jointNull : bSet B
  joint : NamedProbabilityCutReading G (bSet.prod d.training d.testing)
    (namedProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull
  joint_is_probability : NamedProbabilityCutGraph G (bSet.prod d.training d.testing)
    (namedProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull
  rect : NamedRectangleProductLaw G d.trainComplete d.testComplete train.mass test.mass joint.mass
  arithmetic : NamedUpperGridArithmetic G d
  atomic_arithmetic : AtomicGridArithmetic d
  rationals : d.rationals = modelRationalNameCarrier B
  real_order : d.realRatLess = modelRealRationalLessGraph B
  rational_order : ∀ a b : ℚ, a < b → G ≤ bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ d.ratLess

private theorem borel_subset_actual_completion {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) :
    G ≤ σ ⊆ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) := by
  apply namedEvent_subset_of_mem
  intro U
  exact namedCompletedFamily_contains (inf_le_left.trans μ.finite.sigma) inf_le_right
    (inf_le_left.trans (namedBorelOuterNull_empty μ))

set_option maxHeartbeats 1550000 in
/-- Construct the actual normalized split iid experiment for any two
single-stage named reference laws. No rectangle or completion laws are
assumed for the product experiment. -/
theorem exists_namedSplitIidRiskLaws {G : B} {S X σ τ tg tn xg xn : bSet B}
    (train₁ : NamedProbabilityCutReading G S σ tg tn) (test₁ : NamedProbabilityCutReading G X τ xg xn)
    (hTrain : G ≤ bSet.is_func tg) (hTest : G ≤ bSet.is_func xg)
    (r : ℕ) (names : ModelRiskCutNames B) :
    Nonempty (NamedSplitIidRiskLaws train₁ test₁ r names) := by
  obtain ⟨sg,sn,tr,_,hTr,_⟩ := train₁.iid_exists hTrain r
  obtain ⟨xg,xn,te,_,hTe,_⟩ := test₁.iid_exists hTest r
  let St := namedIidCarrier r S
  let Xt := namedIidCarrier r X
  let σt := namedIidCylinderSigma r St σ
  let τt := namedIidCylinderSigma r Xt τ
  let train := tr.completion
  let test := te.completion
  let nS := namedBorelOuterNull St σt tr.mass
  let nX := namedBorelOuterNull Xt τt te.mass
  let d₀ : ModelRiskCutNames B :=
    { names with
      training := St, testing := Xt
      trainComplete := namedCompletedFamily St σt nS
      testComplete := namedCompletedFamily Xt τt nX
      trainNull := nS, trainMeasure := train.graph, testMeasure := test.graph
      realRatLess := modelRealRationalLessGraph B }
  let d := atomicGridNames d₀
  have ht := test.is_probability.function.trans (inf_le_left.trans inf_le_left)
  let joint := namedProductReferenceReading train.reading test.reading ht
  refine ⟨{
    d := d, layout := ⟨rfl,rfl⟩, readouts := ⟨rfl,rfl,rfl,rfl,rfl⟩
    trainBorelGraph := sg, trainBorelNull := sn, testBorelGraph := xg, testBorelNull := xn
    trainBorel := tr, testBorel := te, train_cylinders := hTr, test_cylinders := hTe
    testNull := nX, train := train.reading, test := test.reading
    trainGraph := train.is_probability, testGraph := test.is_probability
    train_completion := rfl, test_completion := rfl
    train_ideal := train.null_ideal, test_ideal := test.null_ideal
    train_null_measured := ?_, test_null_measured := ?_
    train_borel_in_completion := borel_subset_actual_completion tr
    test_borel_in_completion := borel_subset_actual_completion te
    train_borel_mass := fun U => bSet.bv_symm (train.preserves_borel_mass U)
    test_borel_mass := fun U => bSet.bv_symm (test.preserves_borel_mass U)
    jointGraph := _, jointNull := _, joint := joint
    joint_is_probability := namedProductReference_isProbability train.reading test.reading ht
    rect := namedProductReference_rectangle train.reading test.reading ht
    arithmetic := atomicGridNames_upperArithmetic d₀
    atomic_arithmetic := atomicGridNames_arithmetic d₀
    rationals := rfl, real_order := rfl, rational_order := ?_
  }⟩
  · apply namedEvent_subset_of_mem
    intro U
    exact namedBorelOuterNull_in_completion tr inf_le_left inf_le_right
  · apply namedEvent_subset_of_mem
    intro U
    exact namedBorelOuterNull_in_completion te inf_le_left inf_le_right
  · intro a b hab
    change G ≤ bSet.pair (groundRatTag B a) (groundRatTag B b) ∈ᴮ (atomicGridNames d₀).ratLess
    rw [atomicGridNames_rat_lt,if_pos hab]
    exact le_top

#print axioms exists_namedSplitIidRiskLaws

end A4CH
