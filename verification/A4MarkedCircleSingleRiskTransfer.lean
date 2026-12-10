import A4MarkedCircleSingleCompletedTraining
import A4NamedDecoderCompletionNull

/-! The two encodings of the actual marked-circle single-task model
have the same completed laws and transport every lower risk cut. -/

open Lattice A4RationalCovers A4SectionRisk LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem circleIidCompletedAgreement {I : Type} (T : Name I) (n : ℕ) :
    CircleIidCompletedAgreement T n := by
  let P := (circleCanonicalStageReference T).series
  have h := markedCircleIIDCompletion_eq_canonical (circleBorelReading I) P n
  exact ⟨h.1,h.2,markedCircleIIDNullFamily_eq_canonical (circleBorelReading I) P n⟩

theorem markedCircleSingle_lowerCutTransfer {I : Type} (T : Name I) (n : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (q : Name I) :
    riskLowerValue (markedCircleRiskNames T n) q ≤ riskLowerValue ((circleCanonicalStageReference T).single n) q :=
  markedCircleSingle_lowerCutTransfer_of_iidCompletion T n hT (circleIidCompletedAgreement T n) q

theorem markedCircleSingleLowerCutTransfer_actual : markedCircleSingleLowerCutTransfer :=
  fun n q => markedCircleSingle_lowerCutTransfer _ (n+1) smallLebesgueCutFamily_subset_circleParamSpace (rationalNameTag q)

#print axioms markedCircleSingleLowerCutTransfer_actual
end A4MarkedCircle

