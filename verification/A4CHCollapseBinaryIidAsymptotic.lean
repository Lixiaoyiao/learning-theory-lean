import A4CHCollapseBinaryIidComparison

/-! Use the same named rational-risk comparison as on the random-real
side, with the canonical nested sample experiments in the CH collapse. -/

open A4BooleanReal A4Borel A4SectionRisk A4LearningCuts Lattice Fol collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

set_option maxHeartbeats 1400000 in
/-- For every actual Borel fixed marginal and nonempty concept family
on named binary-real subspaces, the constructed CH experiments refute
the same asymptotic first-order comparison of the risk relations. -/
theorem exists_collapse_binary_iid_asymptotic_false {G : 𝔹_collapse}
    [Nonempty (OmegaScoreIndex 𝔹_collapse)] {X Y H graph nulls : CollapseBorelName}
    (μ : NamedProbabilityCutReading G X (namedBinarySubspaceBorel X) graph nulls)
    (hμ : G ≤ bSet.is_func graph) (hX : G ≤ X ⊆ᴮ binaryReals) (hY : G ≤ Y ⊆ᴮ binaryReals)
    (hH : G ≤ H ⊆ᴮ namedBorelConcepts X Y (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y))
    (hne : G ≤ bSet.exists_mem H) (samples r : ℕ → ℕ) (hr : ∀ i, 0 < r i)
    (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ marginal product : ℕ → ModelRiskCutNames 𝔹_collapse,
      let d := booleanSectionLearningRelations product marginal r
      G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
        (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
          (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil)ᶜ := by
  have hStage (i : ℕ) := exists_collapse_binary_iid_no_gap μ hμ hX hY hH hne (samples i) (r i) (hr i) template
  choose K L hCut using hStage
  let marginal (i : ℕ) := atomicGridNames (K i).d
  let product (i : ℕ) := atomicGridNames (L i).d
  exact ⟨marginal,product,booleanSectionLearningFormula_false_of_cutGap product marginal r (1/8) (by norm_num) hCut⟩

#print axioms exists_collapse_binary_iid_asymptotic_false

end A4CH
