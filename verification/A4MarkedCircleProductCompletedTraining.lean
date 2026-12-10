import A4MarkedCircleCompletedRiskTransfer
import A4CHTrainingProductRecordCompletedMeasure
import A4RiskTrainingEventsFromPreimages

/-! Match the actual completed repeated-stage training events in both
directions along the task-major record bijection. -/

open A4Probability A4BooleanReal A4Borel A4RationalCovers A4SectionRisk A4CH LeanPapers.DirectSums.Risk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev canonProduct {I : Type} (T : Name I) (n r : ℕ) := (circleCanonicalStageReference T).product n r
private abbrev nestedSingle {I : Type} (T : Name I) (n : ℕ) :=
  ((circleCanonicalStageReference T).series.reading n).completion.reading

private abbrev nestedProductSigma {I : Type} (T : Name I) (n r : ℕ) :=
  namedIidCylinderSigma r (namedIidCarrier r (namedIidCarrier n (markedCircleInputCarrier I)))
    (namedCompletedFamily (namedIidCarrier n (markedCircleInputCarrier I))
      (namedIidCylinderSigma n (namedIidCarrier n (markedCircleInputCarrier I)) (circleTaggedBorel I 3))
      (namedBorelOuterNull (namedIidCarrier n (markedCircleInputCarrier I))
        (namedIidCylinderSigma n (namedIidCarrier n (markedCircleInputCarrier I)) (circleTaggedBorel I 3))
        ((circleCanonicalStageReference T).series.reading n).mass))

/-- The original grouped product laws, checked against the actual
nested-record iid law and the product test law. -/
structure CircleProductCompletedAgreement {I : Type} (T : Name I) (n r : ℕ)
    (P : NamedIidProductSeries (nestedSingle T n)) : Prop where
  family : (⊤ : B I) ≤ (circleOriginalProductStage T n r).trainComplete =ᴮ
    namedCompletedFamily (namedIidCarrier r (namedIidCarrier n (markedCircleInputCarrier I)))
      (nestedProductSigma T n r)
      (namedBorelOuterNull (namedIidCarrier r (namedIidCarrier n (markedCircleInputCarrier I)))
        (nestedProductSigma T n r) (P.reading r).mass)
  graph : (⊤ : B I) ≤ (circleOriginalProductStage T n r).trainMeasure =ᴮ (P.reading r).completion.graph
  null : (⊤ : B I) ≤ (circleOriginalProductStage T n r).trainNull =ᴮ
    namedBorelOuterNull (namedIidCarrier r (namedIidCarrier n (markedCircleInputCarrier I))) (nestedProductSigma T n r) (P.reading r).mass
  testComplete : (⊤ : B I) ≤ (circleOriginalProductStage T n r).testComplete =ᴮ (canonProduct T n r).testComplete
  testMeasure : (⊤ : B I) ≤ (circleOriginalProductStage T n r).testMeasure =ᴮ (canonProduct T n r).testMeasure

private theorem oldProductTrainFunction {I : Type} (T : Name I) (n r : ℕ) :
    (⊤ : B I) ≤ bSet.is_function (circleOriginalProductStage T n r).trainComplete
      (circleOriginalProductStage T n r).reals (circleOriginalProductStage T n r).trainMeasure := by
  let S := markedCircleProductTrainCompletedFamily I r n
  let g := markedCircleProductTrainProbabilityGraph I r n
  have ext : bSet.B_ext (fun Y : Name I => bSet.is_function S Y g) :=
    bSet.B_ext_inf
      (bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun _ =>
        bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iSup (h := fun _ =>
          bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_const)))))
      (bSet.B_ext_term _ _ bSet.B_ext_subset_right bSet.B_congr_prod_right)
  exact (le_inf (dedekindCutSpace_eq_roundedCutCarrier I) (markedCircleProductTrainProbabilityGraph_is_function I r n)).trans
    (ext _ _)

set_option maxHeartbeats 4200000 in
theorem circleProduct_stageCompletedLawAgreement {I : Type} (T : Name I) (n r : ℕ)
    (P : NamedIidProductSeries (nestedSingle T n)) (h : CircleProductCompletedAgreement T n r P) :
    StageCompletedLawAgreement (⊤ : B I) (circleOriginalProductStage T n r)
      (canonProduct T n r) (circleProductRowLink T n r) := by
  let X := markedCircleInputCarrier I
  let Z := namedIidCarrier r (namedIidCarrier n X)
  let S := namedIidCarrier r (namedIidTrainingTuple X n)
  let p := circleCanonicalStageReference T
  let ν := p.series.reading n
  let Q := p.trainSeries n
  let K := p.productLaw n r
  let a := circleOriginalProductStage T n r
  let b := canonProduct T n r
  let f := namedTrainingProductRecordMap r n X
  let g := namedTrainingProductRecordInverse r n X
  let R := circleProductRowLink T n r
  have hZ : a.training = Z := by
    change circleTupleCarrier (circleTupleCarrier X n) r = _
    rw [circleTupleCarrier_eq_namedIidCarrier, circleTupleCarrier_eq_namedIidCarrier]
  have hS : b.training = S := circleCanonicalProduct_training_eq T n r
  have hlo := oldProductTrainFunction T n r
  have hLeft := hlo.trans (inf_le_left.trans inf_le_left)
  have hRight := K.trainGraph.function.trans (inf_le_left.trans inf_le_left)
  have hNull : (⊤ : B I) ≤ a.trainNull ⊆ᴮ a.trainComplete := by
    apply namedEvent_subset_of_mem
    intro E
    have hN := bSet.mem_congr bSet.bv_refl (inf_le_left.trans h.null) (inf_le_right :
      (⊤ : B I) ⊓ (E ∈ᴮ a.trainNull) ≤ E ∈ᴮ a.trainNull)
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h.family))
      (namedBorelOuterNull_in_completion (P.reading r) inf_le_left hN)
  have hFwd {D : B I} {E : Name I} (hD : D ≤ ⊤) (hE : D ≤ E ∈ᴮ a.trainComplete) :
      let V := namedPreimage g S E
      (D ≤ V ∈ᴮ b.trainComplete) ∧
        D ≤ (Q.reading r).completion.reading.mass V =ᴮ (P.reading r).completion.reading.mass E := by
    have hOld := bSet.mem_congr bSet.bv_refl (hD.trans h.family) hE
    exact Q.completed_preimage_measure P (le_top.trans (namedTrainingRecordInverse_is_function n X))
      (fun _ => (trainingRecordInverse_completion ν inf_le_left inf_le_right).1)
      (fun _ => (trainingRecordInverse_completion ν inf_le_left inf_le_right).2) r hD hOld
  have hBack {D : B I} {E : Name I} (hD : D ≤ ⊤) (hE : D ≤ E ∈ᴮ b.trainComplete) :
      let V := namedPreimage f Z E
      (D ≤ V ∈ᴮ a.trainComplete) ∧
        D ≤ (P.reading r).completion.reading.mass V =ᴮ (Q.reading r).completion.reading.mass E := by
    obtain ⟨hV,hMass⟩ := P.completed_preimage_measure Q (le_top.trans (namedTrainingRecordMap_is_function n X))
      (fun _ => (trainingRecordMap_completion ν inf_le_left inf_le_right).1)
      (fun _ => (trainingRecordMap_completion ν inf_le_left inf_le_right).2) r hD hE
    exact ⟨bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hD.trans h.family)) hV,hMass⟩
  have oldLookup {D : B I} {E : Name I} (hD : D ≤ ⊤) (hE : D ≤ E ∈ᴮ a.trainComplete) :
      D ≤ bSet.pair E ((P.reading r).completion.reading.mass E) ∈ᴮ a.trainMeasure :=
    bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hD.trans h.graph))
      ((le_inf hD (bSet.mem_congr bSet.bv_refl (hD.trans h.family) hE)).trans ((P.reading r).completion.reading.lookup E))
  have oldNull {D : B I} {E : Name I} (hD : D ≤ ⊤) (hE : D ≤ E ∈ᴮ a.trainComplete) :
      D ≤ bihimp (E ∈ᴮ a.trainNull) ((P.reading r).completion.reading.mass E =ᴮ checkedCut 0) := by
    have hOut := (le_inf hD (bSet.mem_congr bSet.bv_refl (hD.trans h.family) hE)).trans
      ((P.reading r).completion.reading.null_iff E)
    apply le_bihimp_iff.mpr
    exact ⟨(le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (hD.trans h.null)) inf_le_right)).trans
      (le_bihimp_iff.mp hOut).1,
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (hD.trans h.null))) (le_bihimp_iff.mp hOut).2⟩
  refine ⟨?_,?_,hlo,K.trainGraph.function,hNull,h.testComplete,h.testMeasure⟩
  · apply TrainingEventsForward.of_preimage_lookups (a := a) (b := b) R g
      ((namedTrainingProductRecordInverse_is_function r n X).trans (inf_le_left.trans inf_le_left))
      (fun s t => (namedTrainingProductRecordMap_inverse_lookup r n X s t).le)
    intro D E hD hE
    rw [show b.training = S from hS]
    let V := namedPreimage g S E
    obtain ⟨hV,eMass⟩ := hFwd hD hE
    have hVlookup : D ≤ bSet.pair V ((Q.reading r).completion.reading.mass V) ∈ᴮ b.trainMeasure :=
      (le_inf hD hV).trans ((Q.reading r).completion.reading.lookup V)
    refine ⟨hV,fun q => ?_,?_⟩
    · let C := D ⊓ (bSet.pair E q ∈ᴮ a.trainMeasure)
      have hQ : C ≤ q =ᴮ (P.reading r).completion.reading.mass E :=
        bSet.eq_of_is_func_of_eq (le_top.trans hLeft) bSet.bv_refl inf_le_right (inf_le_left.trans (oldLookup hD hE))
      exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_trans (inf_le_left.trans eMass) (bSet.bv_symm hQ)))
        bSet.bv_refl (inf_le_left.trans hVlookup)
    · have h0 := (le_bihimp_iff.mp (oldNull hD hE)).1
      exact (le_inf inf_le_left (bSet.bv_trans (inf_le_left.trans eMass) h0)).trans
        (le_bihimp_iff.mp ((le_inf hD hV).trans ((Q.reading r).completion.reading.null_iff V))).2
  · apply TrainingEventsForward.of_preimage_lookups (a := b) (b := a) R.symm f
      ((namedTrainingProductRecordMap_is_function r n X).trans (inf_le_left.trans inf_le_left))
      (fun s t => le_rfl)
    intro D E hD hE
    rw [show a.training = Z from hZ]
    let V := namedPreimage f Z E
    obtain ⟨hV,eMass⟩ := hBack hD hE
    have hElookup : D ≤ bSet.pair E ((Q.reading r).completion.reading.mass E) ∈ᴮ b.trainMeasure :=
      (le_inf hD hE).trans ((Q.reading r).completion.reading.lookup E)
    refine ⟨hV,fun q => ?_,?_⟩
    · let C := D ⊓ (bSet.pair E q ∈ᴮ b.trainMeasure)
      have hQ : C ≤ q =ᴮ (Q.reading r).completion.reading.mass E :=
        bSet.eq_of_is_func_of_eq (le_top.trans hRight) bSet.bv_refl inf_le_right (inf_le_left.trans hElookup)
      exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_trans (inf_le_left.trans eMass) (bSet.bv_symm hQ)))
        bSet.bv_refl (inf_le_left.trans (oldLookup hD hV))
    · have h0 := (le_bihimp_iff.mp ((le_inf hD hE).trans ((Q.reading r).completion.reading.null_iff E))).1
      exact (le_inf inf_le_left (bSet.bv_trans (inf_le_left.trans eMass) h0)).trans (le_bihimp_iff.mp (oldNull hD hV)).2

theorem markedCircleProduct_upperCutTransfer_of_iidCompletion {I : Type} (T : Name I) (n r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (P : NamedIidProductSeries (nestedSingle T n)) (h : CircleProductCompletedAgreement T n r P) (q : Name I) :
    riskUpperValue (markedCircleProductRiskNames T r n) q ≤ riskUpperValue (canonProduct T n r) q :=
  markedCircleProduct_upperCutTransfer_of_completedLaws T n r hT (circleProduct_stageCompletedLawAgreement T n r P h) q

#print axioms markedCircleProduct_upperCutTransfer_of_iidCompletion

end A4MarkedCircle