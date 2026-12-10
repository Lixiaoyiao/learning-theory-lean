import A4RiskSeriesFormula
import A4CHCollapseBinaryIidNamedSamples

/-! In the collapse model the first-order staged formula queries the
genuine single-task and repeat experiments on their actual count bands. -/

open A4BooleanReal A4Borel A4SectionRisk A4LearningCuts A4RiskSeries Lattice Fol collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedIidSingleStageTable (sampleGraph : bSet B) (single : ℕ → ModelRiskCutNames B) : bSet B :=
  stageTable (fun _ => single) (namedIidCountBand sampleGraph)

def namedIidProductStageTable (sampleGraph repeatGraph : bSet B)
    (product : ℕ → ℕ → ModelRiskCutNames B) : bSet B :=
  stageTable (fun _ (p : ℕ × ℕ) => product p.1 p.2) (fun n p =>
    namedIidCountBand sampleGraph n p.1 ⊓ namedIidCountBand repeatGraph n p.2)

theorem stageValue_namedIidSingleStageTable (sampleGraph : bSet B) (single : ℕ → ModelRiskCutNames B)
    (n : ℕ) (q : ℚ) :
    stageValue .lower (rationalTag q) (bSet.of_nat n) (namedIidSingleStageTable sampleGraph single) =
      namedIidLowerCut sampleGraph (fun k l => riskLowerValue (single k) (rationalTag l)) n q :=
  stageValue_stageTable .lower (fun _ => single) (namedIidCountBand sampleGraph) n (rationalTag q)

theorem stageValue_namedIidProductStageTable (sampleGraph repeatGraph : bSet B)
    (product : ℕ → ℕ → ModelRiskCutNames B) (n : ℕ) (q : ℚ) :
    stageValue .upper (rationalTag q) (bSet.of_nat n) (namedIidProductStageTable sampleGraph repeatGraph product) =
      namedIidRepeatedUpperCut sampleGraph repeatGraph
        (fun k r u => riskUpperValue (product k r) (rationalTag u)) n q := by
  rw [namedIidProductStageTable,stageValue_stageTable,iSup_prod]
  change (⨆ k : ℕ, ⨆ r : ℕ, (namedIidCountBand sampleGraph n k ⊓ namedIidCountBand repeatGraph n r) ⊓
      riskUpperValue (product k r) (rationalTag q)) =
    ⨆ k : ℕ, namedIidCountBand sampleGraph n k ⊓
      ⨆ r : ℕ, namedIidCountBand repeatGraph n r ⊓ riskUpperValue (product k r) (rationalTag q)
  apply iSup_congr
  intro k
  rw [inf_iSup_eq']
  exact iSup_congr fun r => inf_assoc _ _ _

def namedIidStageCutRelations (sampleGraph repeatGraph : bSet B)
    (single : ℕ → ModelRiskCutNames B) (product : ℕ → ℕ → ModelRiskCutNames B) : ModelCutRelations B :=
  booleanNamedRepeatCutRelations
    (namedIidRepeatedUpperCut sampleGraph repeatGraph
      (fun k r u => riskUpperValue (product k r) (rationalTag u)))
    (namedIidLowerCut sampleGraph (fun k l => riskLowerValue (single k) (rationalTag l))) repeatGraph

theorem namedIidStagedLearningFormula_eq_learningCutFormula
    (sampleGraph repeatGraph : bSet B)
    (single : ℕ → ModelRiskCutNames B) (product : ℕ → ℕ → ModelRiskCutNames B) :
    let d := namedIidStageCutRelations sampleGraph repeatGraph single product
    let T := namedIidSingleStageTable sampleGraph single
    let J := namedIidProductStageTable sampleGraph repeatGraph product
    boolean_realize_bounded_formula (S := V B)
      (.cons d.margin (.cons T (.cons J (.cons d.order
        (.cons d.rationals (.cons d.positiveRationals .nil)))))) stagedLearningFormula .nil =
    boolean_realize_bounded_formula (S := V B)
      (.cons d.margin (.cons d.lower (.cons d.upper (.cons d.order
        (.cons d.rationals (.cons d.positiveRationals .nil)))))) learningCutFormula .nil := by
  apply stagedLearningFormula_eq_learningCutFormula _ rfl
  · intro n q
    rw [stageValue_namedIidProductStageTable]
    exact (booleanWeightedCutTable_mem _ n q).symm
  · intro n q
    rw [stageValue_namedIidSingleStageTable]
    exact (booleanWeightedCutTable_mem _ n q).symm

set_option maxHeartbeats 1600000 in
/-- Genuine stage graphs refute the staged comparison in the collapse
model along arbitrary internal sample and positive repetition sequences. -/
theorem exists_collapse_binary_iid_staged_false {G : 𝔹_collapse}
    {X Y H graph nulls : CollapseBorelName}
    (μ : NamedProbabilityCutReading G X (namedBinarySubspaceBorel X) graph nulls)
    (hμ : G ≤ bSet.is_func graph) (hX : G ≤ X ⊆ᴮ binaryReals) (hY : G ≤ Y ⊆ᴮ binaryReals)
    (hH : G ≤ H ⊆ᴮ namedBorelConcepts X Y (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y))
    (hne : G ≤ bSet.exists_mem H) (sampleGraph repeatGraph : CollapseBorelName)
    (hSample : G ≤ bSet.is_func' bSet.omega bSet.omega sampleGraph)
    (hRepeat : G ≤ bSet.is_func' bSet.omega bSet.omega repeatGraph)
    (hPos : G ≤ ⨅ i : CollapseBorelName, (i ∈ᴮ bSet.omega) ⟹
      (bSet.pair i (bSet.of_nat 0) ∈ᴮ repeatGraph)ᶜ)
    (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ K : ∀ k : ℕ, NamedIidTrainingRiskLaws μ k (collapseSingleReadouts k X Y H template),
      ∃ L : ∀ k r : ℕ, NamedSplitIidRiskLaws (K k).train (K k).test r (collapseProductReadouts r (K k).d template),
        let single (k : ℕ) := atomicGridNames (K k).d
        let product (k r : ℕ) := atomicGridNames (L k r).d
        let d := namedIidStageCutRelations sampleGraph repeatGraph single product
        let S := namedIidSingleStageTable sampleGraph single
        let J := namedIidProductStageTable sampleGraph repeatGraph product
        G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
          (.cons d.margin (.cons S (.cons J (.cons d.order (.cons d.rationals (.cons d.positiveRationals .nil))))))
          stagedLearningFormula .nil)ᶜ := by
  have hω : ∃ z, z ∈ PSet.aleph_one := by
    simpa only [PSet.aleph_one,Nat.cast_one] using (PSet.card_ex_aleph_exists_mem (n := 1))
  rcases hω with ⟨z,hz⟩
  rw [PSet.mem_unfold] at hz
  obtain ⟨i,_⟩ := hz
  letI : Nonempty (OmegaScoreIndex 𝔹_collapse) := ⟨bSet.check_cast_symm (x := PSet.aleph_one) i⟩
  obtain ⟨K,L,h⟩ := exists_collapse_binary_iid_named_sample_repeat_false μ hμ hX hY hH hne
    sampleGraph repeatGraph hSample hRepeat hPos template
  refine ⟨K,L,?_⟩
  dsimp only
  rw [namedIidStagedLearningFormula_eq_learningCutFormula sampleGraph repeatGraph
    (fun k => atomicGridNames (K k).d) (fun k r => atomicGridNames (L k r).d)]
  exact h

set_option maxHeartbeats 1600000 in
/-- An actual internal probability graph supplies the reference law for
the staged refutation, including its countable additivity and null family. -/
theorem exists_collapse_binary_iid_staged_false_of_graph {G : 𝔹_collapse}
    {X Y H graph nulls : CollapseBorelName}
    (hLaw : NamedProbabilityCutGraph G X (namedBinarySubspaceBorel X) graph nulls)
    (hX : G ≤ X ⊆ᴮ binaryReals) (hY : G ≤ Y ⊆ᴮ binaryReals)
    (hH : G ≤ H ⊆ᴮ namedBorelConcepts X Y (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y))
    (hne : G ≤ bSet.exists_mem H) (sampleGraph repeatGraph : CollapseBorelName)
    (hSample : G ≤ bSet.is_func' bSet.omega bSet.omega sampleGraph)
    (hRepeat : G ≤ bSet.is_func' bSet.omega bSet.omega repeatGraph)
    (hPos : G ≤ ⨅ i : CollapseBorelName, (i ∈ᴮ bSet.omega) ⟹
      (bSet.pair i (bSet.of_nat 0) ∈ᴮ repeatGraph)ᶜ)
    (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ μ : NamedProbabilityCutReading G X (namedBinarySubspaceBorel X) graph nulls,
      ∃ K : ∀ k : ℕ, NamedIidTrainingRiskLaws μ k (collapseSingleReadouts k X Y H template),
        ∃ L : ∀ k r : ℕ, NamedSplitIidRiskLaws (K k).train (K k).test r (collapseProductReadouts r (K k).d template),
          let single (k : ℕ) := atomicGridNames (K k).d
          let product (k r : ℕ) := atomicGridNames (L k r).d
          let d := namedIidStageCutRelations sampleGraph repeatGraph single product
          let S := namedIidSingleStageTable sampleGraph single
          let J := namedIidProductStageTable sampleGraph repeatGraph product
          G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
            (.cons d.margin (.cons S (.cons J (.cons d.order (.cons d.rationals (.cons d.positiveRationals .nil))))))
            stagedLearningFormula .nil)ᶜ := by
  obtain ⟨μ⟩ := hLaw.exists_reading
  exact ⟨μ,exists_collapse_binary_iid_staged_false μ (hLaw.function.trans (inf_le_left.trans inf_le_left))
    hX hY hH hne sampleGraph repeatGraph hSample hRepeat hPos template⟩

#print axioms namedIidStagedLearningFormula_eq_learningCutFormula
#print axioms exists_collapse_binary_iid_staged_false
#print axioms exists_collapse_binary_iid_staged_false_of_graph
end A4CH
