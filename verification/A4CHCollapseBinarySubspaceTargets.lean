import A4CHNamedBinarySubspaceBorel

/-! Canonical concept enumeration for the binary-real presentation of
standard Borel input and label spaces in the actual CH collapse. -/

open A4Borel Lattice collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

theorem collapse_checked_targets_of_binary_subspace_concepts {G : 𝔹_collapse}
    {X Y H : bSet 𝔹_collapse} (hY : G ≤ Y ⊆ᴮ binaryReals)
    (hTargets : G ≤ H ⊆ᴮ namedBorelConcepts X Y
      (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y))
    (hNonempty : G ≤ bSet.exists_mem H) :
    ∃ t : (omegaOne : bSet 𝔹_collapse).type → bSet 𝔹_collapse,
      (∀ i, G ≤ t i ∈ᴮ H) ∧
      ∀ u : bSet 𝔹_collapse, G ⊓ (u ∈ᴮ H) ≤ ⨆ i, u =ᴮ t i :=
  collapse_checked_targets_of_countably_generated_concepts hTargets hNonempty
    (le_top.trans (namedBinarySubspaceGeneratorGraph_typed X))
    (le_top.trans (namedBinarySubspaceGeneratorGraph_typed Y))
    bSet.subset_self bSet.subset_self (namedBinarySubspaceCoordinate Y)
    (fun n => le_top.trans (namedBinarySubspaceCoordinate_measurable Y n))
    (namedBinarySubspaceCoordinates_separate hY)

#print axioms collapse_checked_targets_of_binary_subspace_concepts

end A4CH
