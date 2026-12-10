import A4NamedDecoderCompletionExact
import A4NamedCircleIIDNativeSectionsBorel
import A4NamedCircleIIDBorelUniqueness
import A4CHNamedCompletionBorelCongruence

/-! The actual nested finite IID completions agree with the recursively
constructed canonical IID probability, for every finite sample count. -/

open LeanPapers.DirectSums.Risk A4Probability A4CH A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private abbrev iidSigma (I : Type) (r : ℕ) (X : Name I) :=
  namedIidCylinderSigma r X (circleTaggedBorel I 3)

/-- Exact old-measure completions via native measurable tuple
representations. No stage assumes the arbitrary input names are checked. -/
theorem markedCircleIIDCompletion_eq_BorelRestrictionCompletion (I : Type) (r : ℕ) :
    ((⊤ : B I) ≤ markedCircleIIDCompletedFamily I r =ᴮ
      namedCompletedFamily (markedCircleIIDCarrier I r) (iidSigma I r (markedCircleIIDCarrier I r))
        (namedBorelOuterNull (markedCircleIIDCarrier I r) (iidSigma I r (markedCircleIIDCarrier I r))
          (markedCircleIIDBorelProbabilityReading I r).mass)) ∧
    ((⊤ : B I) ≤ markedCircleIIDProbabilityGraph I r =ᴮ (markedCircleIIDBorelProbabilityReading I r).completion.graph) :=
  decoderCompletedProbability_eq_canonical
    (markedCircleIIDNativePoints I r) (iidSigma I r (markedCircleIIDCarrier I r)) (markedCircleIIDDecodeGraph I r)
    (fairIIDInput_measurePreserving r) (markedCircleIIDDecodeGraph_point r)
    (markedCircleIIDDecodeGraph_is_function I r) (markedCircleIIDNativeSection_borel r)
    (fun h => markedCircleIIDBorel_preimage r h) (markedCircleIIDBorelProbabilityReading I r)

private theorem markedCircleIIDCompletion_eq_of_borelMass {I : Type} (r : ℕ)
    (X : Name I) (hX : X = markedCircleIIDCarrier I r) {g n : Name I}
    (μ : NamedProbabilityCutReading (⊤ : B I) X (iidSigma I r X) g n)
    (hM : ∀ U, (⊤ : B I) ⊓ (U ∈ᴮ iidSigma I r X) ≤
      (markedCircleIIDBorelProbabilityReading I r).mass U =ᴮ μ.mass U) :
    ((⊤ : B I) ≤ markedCircleIIDCompletedFamily I r =ᴮ
      namedCompletedFamily X (iidSigma I r X) (namedBorelOuterNull X (iidSigma I r X) μ.mass)) ∧
    ((⊤ : B I) ≤ markedCircleIIDProbabilityGraph I r =ᴮ μ.completion.graph) := by
  subst X
  have h := markedCircleIIDCompletion_eq_BorelRestrictionCompletion I r
  exact ⟨bSet.bv_trans h.1 (namedCompletionFamily_congr_on_borel (markedCircleIIDBorelProbabilityReading I r) μ hM),
    bSet.bv_trans h.2 (namedCompletionGraph_congr_on_borel (markedCircleIIDBorelProbabilityReading I r) μ hM)⟩

/-- Both the old completed event family and the old completed
probability graph equal the canonical recursively constructed IID law. -/
theorem markedCircleIIDCompletion_eq_canonical {I : Type}
    (μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I))
    (P : NamedIidProductSeries μ) (r : ℕ) :
    ((⊤ : B I) ≤ markedCircleIIDCompletedFamily I r =ᴮ
      namedCompletedFamily (namedIidCarrier r (markedCircleInputCarrier I))
        (iidSigma I r (namedIidCarrier r (markedCircleInputCarrier I)))
        (namedBorelOuterNull (namedIidCarrier r (markedCircleInputCarrier I))
          (iidSigma I r (namedIidCarrier r (markedCircleInputCarrier I))) (P.reading r).mass)) ∧
    ((⊤ : B I) ≤ markedCircleIIDProbabilityGraph I r =ᴮ (P.reading r).completion.graph) := by
  apply markedCircleIIDCompletion_eq_of_borelMass r _ (markedCircleIIDCarrier_eq I r).symm (P.reading r)
  intro U
  apply markedCircleIIDBorelMass_eq_canonical μ P r
  rw [markedCircleIIDCarrier_eq]
  exact inf_le_right

#print axioms markedCircleIIDCompletion_eq_BorelRestrictionCompletion
#print axioms markedCircleIIDCompletion_eq_canonical

end A4MarkedCircle

