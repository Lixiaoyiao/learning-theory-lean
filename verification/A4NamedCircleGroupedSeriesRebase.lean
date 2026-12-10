import A4NamedCircleGroupedBorelUniqueness

/-! Changing only the reading of the same marginal Borel masses leaves
the actual grouped Borel sequence of probability graphs valid. -/

open LeanPapers.DirectSums.Risk A4Probability A4RationalCovers A4BooleanReal A4Borel A4CH
open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def NamedIidProductSeries.withBaseReading {G : B} {X σ g n h m : bSet B}
    {μ : NamedProbabilityCutReading G X σ g n} (P : NamedIidProductSeries μ)
    (ν : NamedProbabilityCutReading G X σ h m)
    (hMass : ∀ U, G ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U) : NamedIidProductSeries ν where
  graph := P.graph
  nulls := P.nulls
  reading := P.reading
  probability := P.probability
  rectangles i U V :=
    bSet.bv_trans (P.rectangles i U V)
      (nonnegativeMulCut_congr_on (inf_le_left.trans (hMass U)) bSet.bv_refl)

end A4CH

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev σ (I : Type) (n : ℕ) (X : Name I) := namedIidCylinderSigma n X (circleTaggedBorel I 3)

/-- Transport the genuine grouped Borel sequence from the old marginal
reading to any reading of the same Borel masses. The actual graphs and
the selected mass names are unchanged. -/
theorem markedCircleGroupedSeries_exists {I : Type} (n : ℕ) (X : Name I)
    (hX : X = markedCircleIIDCarrier I n) {g N : Name I}
    (ν : NamedProbabilityCutReading (⊤ : B I) X (σ I n X) g N)
    (hMass : ∀ U, (⊤ : B I) ⊓ (U ∈ᴮ σ I n X) ≤ (markedCircleIIDBorelProbabilityReading I n).mass U =ᴮ ν.mass U) :
    ∃ P : NamedIidProductSeries ν, ∀ r,
      (P.graph r = markedCircleProductTrainBorelGraph I r n) ∧
      ((P.reading r).mass = (markedCircleProductTrainBorelReading I r n).mass) := by
  subst X
  exact ⟨(markedCircleGroupedBorelProductSeries I n).withBaseReading ν hMass,fun _ => ⟨rfl,rfl⟩⟩

#print axioms markedCircleGroupedSeries_exists
end A4MarkedCircle
