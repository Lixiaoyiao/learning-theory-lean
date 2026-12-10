import A4MarkedCircleCompletedRiskTransfer
import A4CHTrainingRecordCompletedMeasure
import A4RiskTrainingEventsFromPreimages

/-! Match the completed single-task stages using the two directions of
the actual finite-record conversion. -/

open A4Probability A4BooleanReal A4Borel A4RationalCovers A4SectionRisk A4CH LeanPapers.DirectSums.Risk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private abbrev singleCanon {I : Type} (T : Name I) (n : ℕ) := (circleCanonicalStageReference T).single n
private abbrev singleOld {I : Type} (T : Name I) (n : ℕ) := circleOriginalSingleStage T n

structure CircleIidCompletedAgreement {I : Type} (T : Name I) (n : ℕ) : Prop where
  family : (⊤ : B I) ≤ (singleOld T n).trainComplete =ᴮ namedCompletedFamily
    (namedIidCarrier n (markedCircleInputCarrier I))
    (namedIidCylinderSigma n (namedIidCarrier n (markedCircleInputCarrier I)) (circleTaggedBorel I 3))
    (namedBorelOuterNull (namedIidCarrier n (markedCircleInputCarrier I))
      (namedIidCylinderSigma n (namedIidCarrier n (markedCircleInputCarrier I)) (circleTaggedBorel I 3))
      ((circleCanonicalStageReference T).series.reading n).mass)
  graph : (⊤ : B I) ≤ (singleOld T n).trainMeasure =ᴮ ((circleCanonicalStageReference T).series.reading n).completion.graph
  null : (⊤ : B I) ≤ (singleOld T n).trainNull =ᴮ namedBorelOuterNull
    (namedIidCarrier n (markedCircleInputCarrier I))
    (namedIidCylinderSigma n (namedIidCarrier n (markedCircleInputCarrier I)) (circleTaggedBorel I 3))
    ((circleCanonicalStageReference T).series.reading n).mass

set_option maxHeartbeats 1200000 in
private theorem singleOriginalTrainFunction {I : Type} (T : Name I) (n : ℕ) :
    (⊤ : B I) ≤ bSet.is_function (singleOld T n).trainComplete (singleOld T n).reals (singleOld T n).trainMeasure := by
  let S := markedCircleIIDCompletedFamily I n
  let g := markedCircleIIDProbabilityGraph I n
  have ext : bSet.B_ext (fun Y : Name I => bSet.is_function S Y g) :=
    bSet.B_ext_inf
      (bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun _ =>
        bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iSup (h := fun _ =>
          bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_const)))))
      (bSet.B_ext_term _ _ bSet.B_ext_subset_right bSet.B_congr_prod_right)
  exact (le_inf (dedekindCutSpace_eq_roundedCutCarrier I) (markedCircleIIDProbabilityGraph_is_function I n)).trans (ext _ _)

set_option maxHeartbeats 3000000 in
theorem circleSingle_stageCompletedLawAgreement {I : Type} (T : Name I) (n : ℕ)
    (h : CircleIidCompletedAgreement T n) :
    StageCompletedLawAgreement (⊤ : B I) (singleCanon T n) (singleOld T n) (circleSingleRowLink T n) := by
  let X := markedCircleInputCarrier I
  let S := namedIidTrainingTuple X n
  let Z := namedIidCarrier n X
  let hZ : (singleOld T n).training = Z := circleTupleCarrier_eq_namedIidCarrier X n
  let p := circleCanonicalStageReference T
  let k := p.singleLaw n
  let ν := p.series.reading n
  let μ := namedTrainingGraphReading ν
  let a := singleCanon T n
  let b := singleOld T n
  let g := namedTrainingRecordMap n X
  let f := namedTrainingRecordInverse n X
  let R := circleSingleRowLink T n
  refine ⟨?_,?_,k.trainGraph.function,singleOriginalTrainFunction T n,k.train_null_measured,
    circleSingle_testCompletion_agrees T n,circleSingle_testMeasure_agrees T n⟩
  · apply TrainingEventsForward.of_preimage_lookups (a := a) (b := b) R g
      ((namedTrainingRecordMap_is_function n X).trans (inf_le_left.trans inf_le_left))
      (fun s t => (namedTrainingRecordMap_inverse_lookup n X t s).symm.le)
    intro D E hD hE
    change D ≤ E ∈ᴮ _ at hE
    let F := namedPreimage g Z E
    change (D ≤ namedPreimage g b.training E ∈ᴮ b.trainComplete) ∧ _
    rw [show b.training = Z from hZ]
    obtain ⟨hF,hEq⟩ := trainingRecordMap_completion ν hD hE
    have hB : D ≤ F ∈ᴮ b.trainComplete := bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hD.trans h.family)) hF
    have hLookup : D ≤ bSet.pair F (ν.completion.reading.mass F) ∈ᴮ b.trainMeasure :=
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hD.trans h.graph)) ((le_inf hD hF).trans (ν.completion.reading.lookup F))
    refine ⟨hB,fun q => ?_,?_⟩
    · let C := D ⊓ (bSet.pair E q ∈ᴮ a.trainMeasure)
      have hQ : C ≤ q =ᴮ μ.completion.reading.mass E := bSet.eq_of_is_func_of_eq
        (le_top.trans (k.trainGraph.function.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl inf_le_right
        (inf_le_left.trans ((le_inf hD hE).trans (μ.completion.reading.lookup E)))
      have hQ' := bSet.bv_trans (inf_le_left.trans hEq) (bSet.bv_symm hQ)
      exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl hQ') bSet.bv_refl (inf_le_left.trans hLookup)
    · let C := D ⊓ (E ∈ᴮ a.trainNull)
      have h0 : C ≤ μ.completion.reading.mass E =ᴮ checkedCut 0 :=
        (le_inf inf_le_left inf_le_right).trans (le_bihimp_iff.mp ((le_inf hD hE).trans
          (μ.completion.reading.null_iff E))).1
      have h0' := bSet.bv_trans (inf_le_left.trans hEq) h0
      have hN := (le_inf inf_le_left h0').trans (le_bihimp_iff.mp
        ((le_inf hD hF).trans (ν.completion.reading.null_iff F))).2
      exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (le_top.trans h.null)) hN
  · apply TrainingEventsForward.of_preimage_lookups (a := b) (b := a) R.symm f
      ((namedTrainingRecordInverse_is_function n X).trans (inf_le_left.trans inf_le_left))
      (fun s t => le_rfl)
    intro D E hD hE
    let F := namedPreimage f S E
    have hNE := bSet.mem_congr bSet.bv_refl (hD.trans h.family) hE
    obtain ⟨hF,hEq⟩ := trainingRecordInverse_completion ν hD hNE
    have hMeas : D ≤ bSet.pair E (ν.completion.reading.mass E) ∈ᴮ b.trainMeasure :=
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hD.trans h.graph))
        ((le_inf hD hNE).trans (ν.completion.reading.lookup E))
    have hFmeas : D ≤ bSet.pair F (μ.completion.reading.mass F) ∈ᴮ a.trainMeasure :=
      (le_inf hD hF).trans (μ.completion.reading.lookup F)
    refine ⟨hF,fun q => ?_,?_⟩
    · let C := D ⊓ (bSet.pair E q ∈ᴮ b.trainMeasure)
      have hQ : C ≤ q =ᴮ ν.completion.reading.mass E :=
        bSet.eq_of_is_func_of_eq (le_top.trans ((singleOriginalTrainFunction T n).trans
          (inf_le_left.trans inf_le_left))) bSet.bv_refl inf_le_right (inf_le_left.trans hMeas)
      exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl
        (bSet.bv_trans (inf_le_left.trans hEq) (bSet.bv_symm hQ))) bSet.bv_refl (inf_le_left.trans hFmeas)
    · let C := D ⊓ (E ∈ᴮ b.trainNull)
      have hN := bSet.mem_congr bSet.bv_refl (le_top.trans h.null)
        (inf_le_right : C ≤ E ∈ᴮ b.trainNull)
      have h0 : C ≤ ν.completion.reading.mass E =ᴮ checkedCut 0 :=
        (le_inf inf_le_left hN).trans (le_bihimp_iff.mp ((le_inf hD hNE).trans
          (ν.completion.reading.null_iff E))).1
      exact (le_inf inf_le_left (bSet.bv_trans (inf_le_left.trans hEq) h0)).trans
        (le_bihimp_iff.mp ((le_inf hD hF).trans (μ.completion.reading.null_iff F))).2

theorem markedCircleSingle_lowerCutTransfer_of_iidCompletion {I : Type} (T : Name I) (n : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (h : CircleIidCompletedAgreement T n) (q : Name I) :
    riskLowerValue (markedCircleRiskNames T n) q ≤ riskLowerValue ((circleCanonicalStageReference T).single n) q :=
  markedCircleSingle_lowerCutTransfer_of_completedLaws T n hT (circleSingle_stageCompletedLawAgreement T n h) q

#print axioms markedCircleSingle_lowerCutTransfer_of_iidCompletion
end A4MarkedCircle

