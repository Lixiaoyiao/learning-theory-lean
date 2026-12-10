import A4NamedCircleIIDBorelLaw
import A4NamedDecoderCompletionExtension

/-! The canonical completion of the actual IID Borel law has the
original marked-circle IID masses and nullness throughout its domain. -/

open LeanPapers.DirectSums.Risk A4CH A4RationalCovers Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private abbrev iidBorel (I : Type) (n : ℕ) : Name I :=
  namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3)

private abbrev iidOuterNull (I : Type) (n : ℕ) : Name I :=
  namedBorelOuterNull (markedCircleIIDCarrier I n) (iidBorel I n) (markedCircleIIDBorelProbabilityReading I n).mass

private abbrev iidCompletion (I : Type) (n : ℕ) : Name I :=
  namedCompletedFamily (markedCircleIIDCarrier I n) (iidBorel I n) (iidOuterNull I n)

/-- The old IID probability of each canonically completed event equals
the completed mass of its real Borel restriction. -/
theorem markedCircleIIDCanonicalCompletion_matches {I : Type} {Γ : B I} (n : ℕ) (U : Name I)
    (hU : Γ ≤ U ∈ᴮ iidCompletion I n) :
    Γ ≤ bSet.pair U ((markedCircleIIDBorelProbabilityReading I n).completion.reading.mass U) ∈ᴮ
      markedCircleIIDProbabilityGraph I n :=
  decoderBorelCompletion_lookup (markedCircleIIDDecodeGraph_is_function I n)
    (fun h => markedCircleIIDBorel_preimage n h)
    (markedCircleIIDBorelProbabilityReading I n) _ hU

theorem markedCircleIIDCanonicalCompletion_subset (I : Type) (n : ℕ) :
    (⊤ : B I) ≤ iidCompletion I n ⊆ᴮ markedCircleIIDCompletedFamily I n := by
  apply namedEvent_subset_of_mem
  intro U
  have hG := markedCircleIIDCanonicalCompletion_matches n U
    (show (⊤ : B I) ⊓ (U ∈ᴮ iidCompletion I n) ≤ _ from inf_le_right)
  exact bSet.mem_left_of_prod_mem
    (bSet.mem_of_mem_subset (le_top.trans ((markedCircleIIDProbabilityGraph_is_function I n).trans inf_le_right)) hG)

theorem markedCircleIIDCanonicalOuterNull_subset (I : Type) (n : ℕ) :
    (⊤ : B I) ≤ iidOuterNull I n ⊆ᴮ markedCircleIIDNullFamily I n := by
  apply namedEvent_subset_of_mem
  intro U
  exact decoderBorelCompletion_null (markedCircleIIDDecodeGraph_is_function I n)
    (fun h => markedCircleIIDBorel_preimage n h)
    (markedCircleIIDBorelProbabilityReading I n) (markedCircleIIDBorelProbabilityReading I n).completion inf_le_right

#print axioms markedCircleIIDCanonicalCompletion_matches
#print axioms markedCircleIIDCanonicalCompletion_subset
#print axioms markedCircleIIDCanonicalOuterNull_subset

end A4MarkedCircle
