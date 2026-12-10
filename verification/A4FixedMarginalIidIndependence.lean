import A4MarkedCircleSingleRiskTransfer
import A4MarkedCircleProductCompletedTraining
import A4MarkedCircleProductCompletedTest
import A4NamedCircleGroupedCompletionCanonical

/-! Appendix A.4 for the same closed ZFC sentence in the two actual
Boolean-valued models. The random witness uses the paper's marked
circle, with both risks transferred to the canonical IID stages. -/

open Fol Lattice A4RationalCovers A4SectionRisk A4CH LeanPapers.DirectSums.Risk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

set_option maxHeartbeats 3500000 in
theorem circleProductCompletedAgreement {I : Type} (T : Name I) (n r : ℕ) :
    ∃ Q : NamedIidProductSeries ((circleCanonicalStageReference T).series.reading n).completion.reading,
      CircleProductCompletedAgreement T n r Q := by
  let p := circleCanonicalStageReference T
  let ν := p.series.reading n
  let X := namedIidCarrier n (markedCircleInputCarrier I)
  have hX : X = markedCircleIIDCarrier I n := (markedCircleIIDCarrier_eq I n).symm
  let P := ν.iidProductSeries ((p.series.probability n).function.trans (inf_le_left.trans inf_le_left))
  have hOld := markedCircleProductTrainCompletion_eq_canonical r n X hX ν
    (fun U => by
      apply markedCircleIIDBorelMass_eq_canonical (circleBorelReading I) p.series n
      rw [← hX]
      exact inf_le_right) P
  let Q := ν.completion.reading.iidProductSeries (ν.completion.is_probability.function.trans (inf_le_left.trans inf_le_left))
  have hComp := P.completedBase_agree Q r
  have hGraph := P.completedBase_graph_eq Q r
  have hTest := circleProduct_testCompletedAgreement T n r
  exact ⟨Q,bSet.bv_trans hOld.1 (bSet.bv_symm hComp.1),bSet.bv_trans hOld.2.1 (bSet.bv_symm hGraph),
    bSet.bv_trans hOld.2.2 (bSet.bv_symm hComp.2.1),hTest.1,hTest.2⟩

theorem markedCircleProduct_upperCutTransfer {I : Type} (T : Name I) (n r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (q : Name I) :
    riskUpperValue (markedCircleProductRiskNames T r n) q ≤
      riskUpperValue ((circleCanonicalStageReference T).product n r) q := by
  obtain ⟨Q,hQ⟩ := circleProductCompletedAgreement T n r
  exact markedCircleProduct_upperCutTransfer_of_iidCompletion T n r hT Q hQ q

theorem markedCircleProductUpperCutTransfer_actual : markedCircleProductUpperCutTransfer :=
  fun n q => markedCircleProduct_upperCutTransfer _ (n+1) (n+1) smallLebesgueCutFamily_subset_circleParamSpace
    (rationalNameTag q)

theorem randomModel_fixedMarginalIidSeparationSentence_true :
    (⊤ : RandomRealProbabilityAlgebra (PSet.card_ex (Cardinal.aleph 2)).Type) ≤
      boolean_realize_sentence (V (RandomRealProbabilityAlgebra (PSet.card_ex (Cardinal.aleph 2)).Type))
        fixedMarginalIidSeparationSentence :=
  randomModel_fixedMarginalIidSeparationSentence_true_of_cut_le
    markedCircleSingleLowerCutTransfer_actual markedCircleProductUpperCutTransfer_actual

theorem fixedMarginalIidSeparationSentence_independent :
    independent ZFC fixedMarginalIidSeparationSentence :=
  independence_of_fixedMarginalIidSeparationSentence_of_cut_le
    markedCircleSingleLowerCutTransfer_actual markedCircleProductUpperCutTransfer_actual

#print axioms markedCircleProductUpperCutTransfer_actual
#print axioms randomModel_fixedMarginalIidSeparationSentence_true
#print axioms fixedMarginalIidSeparationSentence_independent
end A4MarkedCircle
