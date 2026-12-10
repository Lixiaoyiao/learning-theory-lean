import A4CHNamedTrainingGraphAtoms
import A4CHNamedProductReferenceProbability
import A4CHNamedCompletedReferenceLaw
import A4CHTrainingPointAtoms
import A4CHAtomicGridUpperArithmetic
import A4CHRealRatLess

/-! Install the actual iid experiment on the finite function-graph
records expected by the literal risk formula. -/

open A4BooleanReal A4Borel A4CodedNull A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The ordinary probability data used by the deterministic named
single-task risk proof, built from one actual Borel input probability. -/
structure NamedIidTrainingRiskLaws {G : B} {X σ graph nulls : bSet B}
    (base : NamedProbabilityCutReading G X σ graph nulls) (n : ℕ) (names : ModelRiskCutNames B) where
  d : ModelRiskCutNames B
  layout : d.training = namedIidTrainingTuple X n ∧ d.testing = X
  readouts : d.obsGraph = names.obsGraph ∧ d.labelGraph = names.labelGraph ∧
    d.obsCarrier = names.obsCarrier ∧ d.labelCarrier = names.labelCarrier ∧ d.targets = names.targets
  trainBorel : bSet B
  trainBorel_name : trainBorel = namedTrainingGraphBorel n X σ
  testNull : bSet B
  train : NamedProbabilityCutReading G d.training d.trainComplete d.trainMeasure d.trainNull
  test : NamedProbabilityCutReading G d.testing d.testComplete d.testMeasure testNull
  trainGraph : NamedProbabilityCutGraph G d.training d.trainComplete d.trainMeasure d.trainNull
  testGraph : NamedProbabilityCutGraph G d.testing d.testComplete d.testMeasure testNull
  jointGraph : bSet B
  jointNull : bSet B
  joint : NamedProbabilityCutReading G (bSet.prod d.training d.testing)
    (namedProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull
  joint_probability : NamedProbabilityCutGraph G (bSet.prod d.training d.testing)
    (namedProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull
  rect : NamedRectangleProductLaw G d.trainComplete d.testComplete train.mass test.mass joint.mass
  train_completion : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull
  test_completion : d.testComplete = namedCompletedFamily d.testing σ testNull
  train_borel : G ≤ sigmaFamilyValue d.training trainBorel
  train_ideal : G ≤ sigmaIdealClosureValue d.trainNull
  test_ideal : G ≤ sigmaIdealClosureValue testNull
  train_null_measured : G ≤ d.trainNull ⊆ᴮ d.trainComplete
  test_null_measured : G ≤ testNull ⊆ᴮ d.testComplete
  train_singleton : G ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ trainBorel)
  test_null_empty : G ≤ (∅ : bSet B) ∈ᴮ testNull
  test_singleton_null : G ≤ ⨅ x : bSet B,
    ((x ∈ᴮ d.testing) ⊓ (x ∈ᴮ namedTrainingPointAtoms d.testing testNull)ᶜ) ⟹ (({x} : bSet B) ∈ᴮ testNull)
  diffuse_live : ∀ s, (G ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull)ᶜ ≤
    diffuseTrainingValue d.testing (namedTrainingPointAtoms d.testing testNull) s n
  training_functional : G ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ bSet.is_func s
  null_marginal : ∀ j : Fin n, G ≤ ⨅ C : bSet B, (C ∈ᴮ testNull) ⟹
    (namedTrainingCoordinatePreimage d.training C j.val ∈ᴮ d.trainNull)
  checked_names : atomicGridNames d = d
  arithmetic : NamedUpperGridArithmetic G d
  rationals : d.rationals = modelRationalNameCarrier B
  real_order : d.realRatLess = modelRealRationalLessGraph B
  rational_order : ∀ a b : ℚ, a < b → G ≤ bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ d.ratLess

set_option maxHeartbeats 2100000 in
theorem exists_namedIidTrainingRiskLaws {G : B} {X σ graph nulls : bSet B}
    (base : NamedProbabilityCutReading G X σ graph nulls) (hBase : G ≤ bSet.is_func graph)
    (hIn : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ)) (n : ℕ) (names : ModelRiskCutNames B) :
    Nonempty (NamedIidTrainingRiskLaws base n names) := by
  obtain ⟨ig,inull,ν,_,hCyl,_⟩ := base.iid_exists hBase n
  let S := namedIidTrainingTuple X n
  let sBorel := namedTrainingGraphBorel n X σ
  let tr := namedTrainingGraphReading ν
  let train := tr.completion
  let test := base.completion
  let nS := namedBorelOuterNull S sBorel tr.mass
  let nX := namedBorelOuterNull X σ base.mass
  let d₀ : ModelRiskCutNames B :=
    { names with
      training := S, testing := X
      trainComplete := namedCompletedFamily S sBorel nS
      testComplete := namedCompletedFamily X σ nX
      trainNull := nS, trainMeasure := train.graph, testMeasure := test.graph
      realRatLess := modelRealRationalLessGraph B }
  let d := atomicGridNames d₀
  have ht := test.is_probability.function.trans (inf_le_left.trans inf_le_left)
  let joint := namedProductReferenceReading train.reading test.reading ht
  refine ⟨{
    d := d, layout := ⟨rfl,rfl⟩, readouts := ⟨rfl,rfl,rfl,rfl,rfl⟩
    trainBorel := sBorel, trainBorel_name := rfl, testNull := nX, train := train.reading, test := test.reading
    trainGraph := train.is_probability, testGraph := test.is_probability
    jointGraph := _, jointNull := _, joint := joint
    joint_probability := namedProductReference_isProbability train.reading test.reading ht
    rect := namedProductReference_rectangle train.reading test.reading ht
    train_completion := rfl, test_completion := rfl, train_borel := tr.finite.sigma
    train_ideal := train.null_ideal, test_ideal := test.null_ideal
    train_null_measured := ?_, test_null_measured := ?_
    train_singleton := namedTrainingGraph_singletonBorel base ν hCyl hIn
    test_null_empty := ?_
    test_singleton_null := namedInputDiffuse_singleton_null G X nX
    diffuse_live := namedTrainingGraph_diffuse_live base ν hCyl hIn
    training_functional := namedTrainingGraph_functional G X n
    null_marginal := namedTrainingGraph_nullMarginal base ν hCyl
    checked_names := rfl
    arithmetic := atomicGridNames_upperArithmetic d₀
    rationals := rfl, real_order := rfl, rational_order := ?_
  }⟩
  · apply namedEvent_subset_of_mem
    intro U
    exact namedBorelOuterNull_in_completion tr inf_le_left inf_le_right
  · apply namedEvent_subset_of_mem
    intro U
    exact namedBorelOuterNull_in_completion base inf_le_left inf_le_right
  · exact (le_inf (le_inf le_rfl test.reading.finite.empty_mem) test.reading.finite.empty).trans
      (le_bihimp_iff.mp (test.reading.null_iff _)).2
  · intro a b hab
    change G ≤ bSet.pair (groundRatTag B a) (groundRatTag B b) ∈ᴮ (atomicGridNames d₀).ratLess
    rw [atomicGridNames_rat_lt,if_pos hab]
    exact le_top

#print axioms exists_namedIidTrainingRiskLaws

end A4CH
