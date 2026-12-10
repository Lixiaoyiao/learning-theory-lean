import A4CHNamedIidTrainingRiskLaws
import A4CHNamedSplitIidRiskLaws
import A4CHNamedIidProductSeriesCylinders

/-! The risk-law structures are built from the very probability series
used in the first-order stage presentation. -/

open A4BooleanReal A4Borel A4CodedNull A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 2100000 in
def namedIidTrainingRiskLaws_of_series {G : B} {X σ graph nulls : bSet B}
    (base : NamedProbabilityCutReading G X σ graph nulls) (P : NamedIidProductSeries base)
    (hIn : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ)) (n : ℕ) (names : ModelRiskCutNames B) :
    NamedIidTrainingRiskLaws base n names := by
  let ν := P.reading n
  have hCyl := P.cylinders n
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
  refine {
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
  }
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

private theorem borel_subset_actual_completion {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) :
    G ≤ σ ⊆ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) := by
  apply namedEvent_subset_of_mem
  intro U
  exact namedCompletedFamily_contains (inf_le_left.trans μ.finite.sigma) inf_le_right
    (inf_le_left.trans (namedBorelOuterNull_empty μ))

set_option maxHeartbeats 1550000 in
/-- Construct the split iid risk experiment from the supplied internal series. -/
def namedSplitIidRiskLaws_of_series {G : B} {S X σ τ tg tn xg xn : bSet B}
    (train₁ : NamedProbabilityCutReading G S σ tg tn) (test₁ : NamedProbabilityCutReading G X τ xg xn)
    (T : NamedIidProductSeries train₁) (U : NamedIidProductSeries test₁)
    (r : ℕ) (names : ModelRiskCutNames B) :
    NamedSplitIidRiskLaws train₁ test₁ r names := by
  let tr := T.reading r
  let te := U.reading r
  have hTr := T.cylinders r
  have hTe := U.cylinders r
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
  refine {
    d := d, layout := ⟨rfl,rfl⟩, readouts := ⟨rfl,rfl,rfl,rfl,rfl⟩
    trainBorelGraph := T.graph r, trainBorelNull := T.nulls r
    testBorelGraph := U.graph r, testBorelNull := U.nulls r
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
  }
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

/-- The graph-layout transport and subsequent completions give the
literal probability fields of the single-task stage. -/
theorem namedIidTrainingRiskLaws_of_series_fields {G : B} {X σ graph nulls : bSet B}
    (base : NamedProbabilityCutReading G X σ graph nulls) (P : NamedIidProductSeries base)
    (hIn : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ)) (n : ℕ) (names : ModelRiskCutNames B) :
    let K := namedIidTrainingRiskLaws_of_series base P hIn n names
    let tr := namedTrainingGraphReading (P.reading n)
    let Z := namedIidTrainingTuple X n
    let W := namedTrainingGraphBorel n X σ
    let N := namedBorelOuterNull Z W tr.mass
    let N' := namedBorelOuterNull X σ base.mass
    K.d.trainMeasure = tr.completion.graph ∧ K.d.testMeasure = base.completion.graph ∧
      K.d.trainComplete = namedCompletedFamily Z W N ∧ K.d.testComplete = namedCompletedFamily X σ N' ∧
      K.d.trainNull = N ∧ K.testNull = N' :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The split stage uses the two supplied iid Borel laws and precisely
their completed sigma algebras, probabilities and outer null families. -/
theorem namedSplitIidRiskLaws_of_series_fields {G : B} {S X σ τ tg tn xg xn : bSet B}
    (train₁ : NamedProbabilityCutReading G S σ tg tn) (test₁ : NamedProbabilityCutReading G X τ xg xn)
    (T : NamedIidProductSeries train₁) (U : NamedIidProductSeries test₁)
    (r : ℕ) (names : ModelRiskCutNames B) :
    let L := namedSplitIidRiskLaws_of_series train₁ test₁ T U r names
    let S' := namedIidCarrier r S
    let X' := namedIidCarrier r X
    let σ' := namedIidCylinderSigma r S' σ
    let τ' := namedIidCylinderSigma r X' τ
    let N := namedBorelOuterNull S' σ' (T.reading r).mass
    let N' := namedBorelOuterNull X' τ' (U.reading r).mass
    L.trainBorelGraph = T.graph r ∧ L.testBorelGraph = U.graph r ∧
      L.d.trainMeasure = (T.reading r).completion.graph ∧ L.d.testMeasure = (U.reading r).completion.graph ∧
      L.d.trainComplete = namedCompletedFamily S' σ' N ∧ L.d.testComplete = namedCompletedFamily X' τ' N' ∧
      L.d.trainNull = N ∧ L.testNull = N' :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms namedIidTrainingRiskLaws_of_series_fields
#print axioms namedSplitIidRiskLaws_of_series_fields
end A4CH
