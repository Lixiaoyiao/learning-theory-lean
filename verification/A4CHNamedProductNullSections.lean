import A4CHZeroSectionScores
import A4CHNamedGeneralFubini
import A4CHBayesPrefixGoodHigh

/-! Fubini turns the actual joint null prefix exception into a single
named train-null exceptional set of nonnull test fibres. -/

open Lattice A4Borel A4CodedNull A4BooleanReal A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev namedExperimentProductBorel (S X σ τ : bSet B) :=
  generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)

theorem namedProductBorel_massZero_testSections {Γ : B}
    {S X σ τ trainGraph testGraph jointGraph trainNull testNull jointNull : bSet B}
    (train : NamedProbabilityCutReading Γ S σ trainGraph trainNull)
    (test : NamedProbabilityCutReading Γ X τ testGraph testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod S X) (namedExperimentProductBorel S X σ τ) jointGraph jointNull)
    (hRect : NamedRectangleProductLaw Γ σ τ train.mass test.mass joint.mass)
    (hTest : Γ ≤ bSet.is_func testGraph) (H : bSet B)
    (hH : Γ ≤ H ∈ᴮ namedExperimentProductBorel S X σ τ) (h0 : Γ ≤ joint.mass H =ᴮ checkedCut 0) :
    ∃ Z : bSet B, (Γ ≤ Z ∈ᴮ trainNull) ∧
      ∀ s : bSet B, (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ Z)ᶜ ≤ namedRelationSection X H s ∈ᴮ testNull := by
  obtain ⟨f,hSections,hVal,_,hI⟩ := namedProductBorel_section_integral train test joint hRect hTest H hH
  obtain ⟨Z,hN,hZ⟩ := namedScore_zero_off_trainNull train f (fun m hm =>
    bSet.bv_rw'' (bSet.bv_trans hI h0) ((f.namedIntegral_grid_bounds train.finite train.one m hm).trans inf_le_left)
      bSet.B_ext_subset_right)
  refine ⟨Z,hN,fun s => ?_⟩
  let D := (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ Z)ᶜ
  have hRead : D ≤ test.mass (namedRelationSection X H s) =ᴮ checkedCut 0 := by
    rw [← hVal s]
    exact hZ s
  exact (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans (hSections s))) hRead).trans
    (le_bihimp_iff.mp (test.null_iff _)).2

theorem namedProductBorel_null_testSections {Γ : B}
    {S X σ τ trainGraph testGraph jointGraph trainNull testNull jointNull : bSet B}
    (train : NamedProbabilityCutReading Γ S σ trainGraph trainNull)
    (test : NamedProbabilityCutReading Γ X τ testGraph testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod S X) (namedExperimentProductBorel S X σ τ) jointGraph jointNull)
    (hRect : NamedRectangleProductLaw Γ σ τ train.mass test.mass joint.mass)
    (hTest : Γ ≤ bSet.is_func testGraph) (H : bSet B)
    (hH : Γ ≤ H ∈ᴮ namedExperimentProductBorel S X σ τ) (h0 : Γ ≤ H ∈ᴮ jointNull) :
    ∃ Z : bSet B, (Γ ≤ Z ∈ᴮ trainNull) ∧
      ∀ s : bSet B, (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ Z)ᶜ ≤ namedRelationSection X H s ∈ᴮ testNull :=
  namedProductBorel_massZero_testSections train test joint hRect hTest H hH
    ((le_inf (le_inf le_rfl hH) h0).trans (le_bihimp_iff.mp (joint.null_iff H)).1)

/-- No separate null-section assumption is needed for a Bayes prefix
exception under the genuine product law. -/
theorem namedBayesPrefixBad_testNull_off_trainNull {Γ : B} (d : ModelRiskCutNames B)
    {graph trainNull testNull jointNull : bSet B} {a : ℚ} {t : OmegaScoreIndex B → bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) graph jointNull)
    (P : NamedBayesScorePackage joint d.obsGraph d.labelGraph t a)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (hTest : Γ ≤ bSet.is_func d.testMeasure)
    (hIdeal : Γ ≤ sigmaIdealClosureValue jointNull)
    (hNulls : Γ ≤ jointNull ⊆ᴮ namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete) (i : OmegaScoreIndex B) :
    ∃ Z : bSet B, (Γ ≤ Z ∈ᴮ trainNull) ∧
      ∀ s : bSet B, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ Z)ᶜ ≤
        namedRelationSection d.testing (namedBayesPrefixBad P i) s ∈ᴮ testNull := by
  have hn := namedBayesPrefixBad_null P hIdeal i
  exact namedProductBorel_null_testSections train test joint hRect hTest _ (bSet.mem_of_mem_subset hNulls hn) hn

#print axioms namedProductBorel_null_testSections
#print axioms namedBayesPrefixBad_testNull_off_trainNull

end A4CH
