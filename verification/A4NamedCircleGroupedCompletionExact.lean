import A4NamedDecoderCompletionNull
import A4NamedDecoderCompletionExact
import A4NamedCircleGroupedNativeSectionsBorel
import A4CHNamedCompletionBorelCongruence

/-! Completion of the actual task-major training sampler, with all
independently measurable native sections represented in the model. -/

open LeanPapers.DirectSums.Risk A4Probability A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The actual task-major training decoder has the canonical
completion of its literal grouped Borel probability. -/
theorem markedCircleProductTrainCompletion_eq_BorelRestrictionCompletion (I : Type) (r n : ℕ) :
    ((⊤ : B I) ≤ markedCircleProductTrainCompletedFamily I r n =ᴮ
      namedCompletedFamily (markedCircleProductTrainCarrier I r n) (markedCircleProductTrainBorel I r n)
        (namedBorelOuterNull (markedCircleProductTrainCarrier I r n) (markedCircleProductTrainBorel I r n)
          (markedCircleProductTrainBorelReading I r n).mass)) ∧
    ((⊤ : B I) ≤ markedCircleProductTrainProbabilityGraph I r n =ᴮ
      (markedCircleProductTrainBorelReading I r n).completion.graph) :=
  decoderCompletedProbability_eq_canonical
    (markedCircleGroupedNativePoints I r n) (markedCircleProductTrainBorel I r n) (markedCircleProductTrainDecodeGraph I r n)
    (fairMarkedCircleProductTrain_measurePreserving r n) (markedCircleGroupedDecodeGraph_point r n)
    (markedCircleProductTrainDecodeGraph_is_function I r n) (markedCircleGroupedNativeSection_borel r n)
    (fun h => markedCircleProductTrainBorel_preimage r n h) (markedCircleProductTrainBorelReading I r n)

theorem markedCircleProductTrainNull_eq_BorelRestrictionCompletion (I : Type) (r n : ℕ) :
    (⊤ : B I) ≤ markedCircleProductTrainNullFamily I r n =ᴮ
      namedBorelOuterNull (markedCircleProductTrainCarrier I r n) (markedCircleProductTrainBorel I r n)
        (markedCircleProductTrainBorelReading I r n).mass :=
  decoderCompletedNull_eq_canonical_of_graph (markedCircleProductTrainCarrier I r n) (markedCircleProductTrainBorel I r n)
    (markedCircleProductTrainDecodeGraph I r n) (markedCircleProductTrainDecodeGraph_is_function I r n)
    (markedCircleProductTrainBorelReading I r n) (markedCircleProductTrainCompletion_eq_BorelRestrictionCompletion I r n).2

/-- Equality on all grouped Borel probabilities determines the actual
completed training domain, graph and full null family. -/
theorem markedCircleProductTrainCompletion_eq_of_borelMass {I : Type} (r n : ℕ) {X σ : Name I}
    (hX : X = markedCircleProductTrainCarrier I r n) (hσ : σ = markedCircleProductTrainBorel I r n) {g z : Name I}
    (μ : NamedProbabilityCutReading (⊤ : B I) X σ g z)
    (hM : ∀ U, (⊤ : B I) ⊓ (U ∈ᴮ σ) ≤ (markedCircleProductTrainBorelReading I r n).mass U =ᴮ μ.mass U) :
    ((⊤ : B I) ≤ markedCircleProductTrainCompletedFamily I r n =ᴮ
      namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) ∧
    ((⊤ : B I) ≤ markedCircleProductTrainProbabilityGraph I r n =ᴮ μ.completion.graph) ∧
    ((⊤ : B I) ≤ markedCircleProductTrainNullFamily I r n =ᴮ namedBorelOuterNull X σ μ.mass) := by
  subst X
  subst σ
  have h := markedCircleProductTrainCompletion_eq_BorelRestrictionCompletion I r n
  let base := markedCircleProductTrainBorelReading I r n
  exact ⟨bSet.bv_trans h.1 (namedCompletionFamily_congr_on_borel base μ hM),
    bSet.bv_trans h.2 (namedCompletionGraph_congr_on_borel base μ hM),
    bSet.bv_trans (markedCircleProductTrainNull_eq_BorelRestrictionCompletion I r n)
      (namedBorelOuterNull_congr_on_borel base μ hM)⟩

#print axioms markedCircleProductTrainCompletion_eq_BorelRestrictionCompletion
#print axioms markedCircleProductTrainCompletion_eq_of_borelMass

end A4MarkedCircle

