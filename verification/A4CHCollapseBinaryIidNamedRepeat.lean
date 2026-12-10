import A4CHCollapseBinaryIidComparison
import A4LearningCutFormula

/-! Refute asymptotic separation for internally varying repeat counts,
using the same actual marginal experiment for every case of a count. -/

open A4BooleanReal A4Borel A4SectionRisk A4LearningCuts Lattice Fol collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

set_option maxHeartbeats 2000000 in
theorem exists_collapse_binary_iid_named_repeat_false {G : 𝔹_collapse}
    [Nonempty (OmegaScoreIndex 𝔹_collapse)] {X Y H graph nulls : CollapseBorelName}
    (μ : NamedProbabilityCutReading G X (namedBinarySubspaceBorel X) graph nulls)
    (hμ : G ≤ bSet.is_func graph) (hX : G ≤ X ⊆ᴮ binaryReals) (hY : G ≤ Y ⊆ᴮ binaryReals)
    (hH : G ≤ H ⊆ᴮ namedBorelConcepts X Y (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y))
    (hne : G ≤ bSet.exists_mem H) (samples : ℕ → ℕ) (repeatGraph : CollapseBorelName)
    (hRepeat : G ≤ bSet.is_func repeatGraph)
    (hPos : ∀ n : ℕ, G ⊓ (bSet.pair (bSet.of_nat n) (bSet.of_nat 0) ∈ᴮ repeatGraph) ≤ ⊥)
    (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ K : ∀ n : ℕ, NamedIidTrainingRiskLaws μ (samples n) (collapseSingleReadouts (samples n) X Y H template),
      ∃ L : ∀ n r : ℕ, NamedSplitIidRiskLaws (K n).train (K n).test r (collapseProductReadouts r (K n).d template),
        let upper (n : ℕ) (u : ℚ) := ⨆ r : ℕ, (bSet.pair (bSet.of_nat n) (bSet.of_nat r) ∈ᴮ repeatGraph) ⊓
          riskUpperValue (atomicGridNames (L n r).d) (rationalTag u)
        let lower (n : ℕ) (l : ℚ) := riskLowerValue (atomicGridNames (K n).d) (rationalTag l)
        let d := booleanNamedRepeatCutRelations upper lower repeatGraph
        G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
          (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
            (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil)ᶜ := by
  let K (n : ℕ) := Classical.choice (exists_namedIidTrainingRiskLaws μ hμ (namedBinarySubspaceSingletons_measurable hX)
    (samples n) (collapseSingleReadouts (samples n) X Y H template))
  let L (n r : ℕ) := Classical.choice (exists_namedSplitIidRiskLaws (K n).train (K n).test
    ((K n).trainGraph.function.trans (inf_le_left.trans inf_le_left))
    ((K n).testGraph.function.trans (inf_le_left.trans inf_le_left)) r (collapseProductReadouts r (K n).d template))
  let w (n r : ℕ) := (bSet.pair (bSet.of_nat n) (bSet.of_nat r) ∈ᴮ repeatGraph)
  let U (n r : ℕ) (u : ℚ) := riskUpperValue (atomicGridNames (L n r).d) (rationalTag u)
  let V (n : ℕ) (l : ℚ) := riskLowerValue (atomicGridNames (K n).d) (rationalTag l)
  refine ⟨K,L,booleanNamedRepeatLearningFormula_false
    (fun n u => ⨆ r : ℕ, w n r ⊓ U n r u) V repeatGraph (1/8) (by norm_num) ?_⟩
  intro n r u l h
  change (G ⊓ w n r) ⊓ ((⨆ k : ℕ, w n k ⊓ U n k u) ⊓ V n l) ≤ ⊥
  rw [iSup_inf_eq',inf_iSup_eq']
  apply iSup_le
  intro k
  by_cases he : k = r
  · subst k
    by_cases hr : 0 < r
    · have hModel := collapse_binary_iid_no_gap hX hY hH hne (samples n) r hr template (K n) (L n r) u l h
      exact (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_left.trans inf_le_right)))
        (inf_le_right.trans inf_le_right)).trans hModel
    · have hr0 : r = 0 := by omega
      subst r
      exact inf_le_left.trans (hPos n)
  · have hx : (G ⊓ w n r) ⊓ ((w n k ⊓ U n k u) ⊓ V n l) ≤ bSet.of_nat k =ᴮ bSet.of_nat r :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans (inf_le_left.trans hRepeat)) bSet.bv_refl
        (inf_le_right.trans (inf_le_left.trans inf_le_left)) (inf_le_left.trans inf_le_right)
    exact hx.trans_eq (bSet.of_nat_inj' he)

#print axioms exists_collapse_binary_iid_named_repeat_false

end A4CH
