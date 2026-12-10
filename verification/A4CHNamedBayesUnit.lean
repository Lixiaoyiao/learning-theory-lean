import A4CHNamedBayesEnvelope
import A4CHNamedIntegralComplement

/-! The finite prior Bayes cut is a genuine unit probability for the
actual measurable partition of the named joint space. -/

open A4BooleanReal A4Borel Lattice
open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

theorem bayesPatternWeight_le_one (π : RationalPrior Θ) (p : BayesPattern Θ) :
    bayesPatternWeight π p ≤ 1 := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [bayesPatternWeight_cast,Rat.cast_one]
  exact bayesAccuracy_le_one _ _

theorem namedFinitePriorBayesExpectation_unit {G : B} {Z σ obs lab : bSet B}
    {μ : bSet B → bSet B} (law : NamedFiniteCutLaw G Z σ μ)
    (one : G ≤ μ Z =ᴮ checkedCut 1) (t : Θ → bSet B) (π : RationalPrior Θ)
    (hObs : ∀ i j, G ≤ graphAgreementEvent Z obs (t i) (t j) ∈ᴮ σ)
    (hLab : ∀ i j, G ≤ graphAgreementEvent Z lab (t i) (t j) ∈ᴮ σ) :
    G ≤ namedFinitePriorBayesExpectation Z obs lab t μ π ∈ᴮ roundedCutCarrier B ∧
      G ≤ namedFinitePriorBayesExpectation Z obs lab t μ π ⊆ᴮ checkedCut 1 := by
  let P := namedBayesPattern Z obs lab t
  have hP (p : BayesPattern Θ) : G ≤ P p ∈ᴮ σ := namedBayesPattern_sigma t p law.sigma hObs hLab
  have hm (p : BayesPattern Θ) : G ≤ μ (P p) ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl (hP p)).trans (law.typed _)
  have h₀ (p : BayesPattern Θ) : G ≤ checkedCut 0 ⊆ᴮ μ (P p) :=
    (le_inf le_rfl (hP p)).trans (law.nonnegative _)
  refine ⟨finiteWeightedCut_typed _ _ hm,?_⟩
  have hOne := namedPartition_weightOne law one P hP
    (fun p z => bSet.mem_of_mem_subset (inf_le_left.trans (sigmaEvent_subset law.sigma (hP p))) inf_le_right)
    (fun z => inf_le_right.trans_eq (namedBayesPattern_cover Z obs lab t z))
    (fun _ _ h => le_top.trans (namedBayesPattern_disjoint Z obs lab t h))
  have hUpper : G ≤ finiteWeightedCut (bayesPatternWeight π) (fun p => μ (P p)) ⊆ᴮ
      finiteWeightedCut (fun _ : BayesPattern Θ => 1) (fun p => μ (P p)) := by
    apply finiteCutSum_mono
    intro i
    exact scaleCut_coeff_le_of_nonnegative (hm _) (h₀ _) (bayesPatternWeight_nonnegative π _)
      (bayesPatternWeight_le_one π _)
  exact bSet.bv_rw'' hOne hUpper bSet.B_ext_subset_right

#print axioms namedFinitePriorBayesExpectation_unit

end A4CH
