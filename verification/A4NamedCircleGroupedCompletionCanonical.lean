import A4NamedCircleGroupedCompletionExact
import A4NamedCircleGroupedSeriesRebase

/-! The original completed grouped sampler agrees with every recursive
IID product of the same Borel row law. -/

open LeanPapers.DirectSums.Risk A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev rowBorel (I : Type) (n : ℕ) (X : Name I) :=
  namedIidCylinderSigma n X (circleTaggedBorel I 3)
private abbrev groupedCarrier {I : Type} (r : ℕ) (X : Name I) :=
  namedIidCarrier r X
private abbrev groupedBorel (I : Type) (r n : ℕ) (X : Name I) :=
  namedIidCylinderSigma r (groupedCarrier r X) (rowBorel I n X)

theorem markedCircleProductTrainCompletion_eq_canonical {I : Type} (r n : ℕ)
    (X : Name I) (hX : X = markedCircleIIDCarrier I n) {g z : Name I}
    (μ : NamedProbabilityCutReading (⊤ : B I) X (rowBorel I n X) g z)
    (hM : ∀ U, (⊤ : B I) ⊓ (U ∈ᴮ rowBorel I n X) ≤
      (markedCircleIIDBorelProbabilityReading I n).mass U =ᴮ μ.mass U)
    (P : NamedIidProductSeries μ) :
    ((⊤ : B I) ≤ markedCircleProductTrainCompletedFamily I r n =ᴮ
      namedCompletedFamily (groupedCarrier r X) (groupedBorel I r n X)
        (namedBorelOuterNull (groupedCarrier r X) (groupedBorel I r n X) (P.reading r).mass)) ∧
    ((⊤ : B I) ≤ markedCircleProductTrainProbabilityGraph I r n =ᴮ (P.reading r).completion.graph) ∧
    ((⊤ : B I) ≤ markedCircleProductTrainNullFamily I r n =ᴮ
      namedBorelOuterNull (groupedCarrier r X) (groupedBorel I r n X) (P.reading r).mass) := by
  subst X
  obtain ⟨Q,hQ⟩ := markedCircleGroupedSeries_exists n (markedCircleIIDCarrier I n) rfl μ hM
  have hC := (markedCircleGroupedTrainCarrier_eq I r n).symm
  have hσ : groupedBorel I r n (markedCircleIIDCarrier I n) = markedCircleProductTrainBorel I r n := by
    show namedIidCylinderSigma r (namedIidCarrier r (markedCircleIIDCarrier I n))
      (rowBorel I n (markedCircleIIDCarrier I n)) = _
    rw [hC]
    rfl
  apply markedCircleProductTrainCompletion_eq_of_borelMass r n hC hσ (P.reading r)
  intro U
  rw [← (hQ r).2]
  exact (Q.reading r).mass_eq_of_graph_eq (P.reading r)
    ((P.probability r).function.trans (inf_le_left.trans inf_le_left)) (Q.graph_eq P r) U

#print axioms markedCircleProductTrainCompletion_eq_canonical
end A4MarkedCircle
