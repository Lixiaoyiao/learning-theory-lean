import A4NamedDecoderBorelLaw
import A4NamedCircleIIDBorelPreimage
import A4NamedCircleIIDCylinderLaw

/-! The real marked-circle IID graph, restricted to its generated
cylinder sigma algebra, is an internal probability with the exact
IID cylinder law. -/

open LeanPapers.DirectSums.Risk A4CH A4RationalCovers Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The old IID graph on its entire canonical Borel carrier. -/
def markedCircleIIDBorelProbabilityGraph (I : Type) (n : ℕ) : Name I :=
  decoderBorelProbabilityGraph (markedCircleIIDCarrier I n)
    (namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3))
    (markedCircleIIDDecodeGraph I n)

theorem markedCircleIIDBorelProbabilityGraph_law (I : Type) (n : ℕ) :
    NamedProbabilityCutGraph (⊤ : B I) (markedCircleIIDCarrier I n)
      (namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3))
      (markedCircleIIDBorelProbabilityGraph I n) (markedCircleIIDNullFamily I n) :=
  decoderBorelProbabilityGraph_law _ _ _
    (namedIidCylinderSigma_sigma n _ _) (markedCircleIIDDecodeGraph_is_function I n)
    (fun h => markedCircleIIDBorel_preimage n h)

set_option maxHeartbeats 1000000 in
theorem markedCircleIIDBorelProbabilityGraph_cylinderLaw (I : Type) (n : ℕ) :
    NamedIidCylinderGraphLaw (⊤ : B I) n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleIIDBorelProbabilityGraph I n) := by
  intro U p a
  let Z := markedCircleIIDCarrier I n
  let σ := circleTaggedBorel I 3
  let W := namedIidCylinderEvent n Z U
  let P := (⊤ : B I) ⊓ (⨅ i, (U i ∈ᴮ σ) ⊓ (bSet.pair (U i) (p i) ∈ᴮ markedCircleBorelProbabilityGraph I))
  change P ⊓ (bSet.pair W a ∈ᴮ markedCircleIIDBorelProbabilityGraph I n) ≤ a =ᴮ namedIidCutProduct n p
  have hOld : P ⊓ (bSet.pair W a ∈ᴮ markedCircleIIDProbabilityGraph I n) ≤ a =ᴮ namedIidCutProduct n p :=
    markedCircleIIDCylinderGraphLaw I n U p a
  have hNew : (bSet.pair W a ∈ᴮ markedCircleIIDBorelProbabilityGraph I n) ≤
      bSet.pair W a ∈ᴮ markedCircleIIDProbabilityGraph I n := by
    rw [markedCircleIIDBorelProbabilityGraph,decoderBorelProbabilityGraph_lookup]
    exact inf_le_right
  exact (inf_le_inf_left P hNew).trans hOld

/-- The selected named mass of the real IID graph's Borel restriction. -/
def markedCircleIIDBorelProbabilityReading (I : Type) (n : ℕ) :
    NamedProbabilityCutReading (⊤ : B I) (markedCircleIIDCarrier I n)
      (namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3))
      (markedCircleIIDBorelProbabilityGraph I n) (markedCircleIIDNullFamily I n) :=
  Classical.choice (markedCircleIIDBorelProbabilityGraph_law I n).exists_reading

theorem markedCircleIIDBorelProbabilityReading_cylinderLaw (I : Type) (n : ℕ)
    (μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) :
    NamedIidCylinderLaw (⊤ : B I) n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3)
      μ.mass (markedCircleIIDBorelProbabilityReading I n).mass :=
  (markedCircleIIDBorelProbabilityGraph_cylinderLaw I n).read μ (markedCircleIIDBorelProbabilityReading I n)

#print axioms markedCircleIIDBorelProbabilityGraph_law
#print axioms markedCircleIIDBorelProbabilityReading_cylinderLaw

end A4MarkedCircle
