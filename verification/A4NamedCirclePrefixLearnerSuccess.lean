import A4NamedCirclePrefixLearnerGraph

/-! The actual named predictor succeeds on the shared-prefix good event in
the same success predicate used to define its product risk. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 1200000

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem namedProductRecordsFit_of_observation {I : Type} {Γ : B I} (T : Name I) (r n : ℕ)
    (D : Fin r → NamedCircleRecords I n) (kind : Fin r → Bool) (target x : Fin r → Name I)
    (hTarget : ∀ i, Γ ≤ circleTargetName (kind i) (target i) ∈ᴮ markedCircleTargetCarrier T)
    (hTargetPoint : ∀ i, Γ ≤ target i ∈ᴮ circleParamSpace I)
    (hInput : ∀ i j, Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I)
    (hObs : ∀ i j, Γ ≤ (D i j).outputName ∈ᴮ markedCircleLabelCarrier I)
    (hTest : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I)
    (hObserve : Γ ≤ bSet.pair (bSet.pair (circleTupleName r (fun i => circleTargetName (kind i) (target i)))
      (bSet.pair (circleTupleName r (fun i => circleTupleName n (fun j => (D i j).inputName))) (circleTupleName r x)))
      (circleTupleName r (fun i => circleTupleName n (fun j => (D i j).outputName))) ∈ᴮ markedCircleProductObservationGraph T r n) :
    ∀ i, NamedRecordsFit (D i) (kind i) (target i) Γ := by
  let s := fun i => circleTupleName n (fun j => (D i j).inputName)
  let a := fun i => circleTupleName n (fun j => (D i j).outputName)
  let t := fun i => circleTargetName (kind i) (target i)
  have hs : ∀ i, Γ ≤ s i ∈ᴮ markedCircleIIDCarrier I n := fun i => circleTupleName_mem _ _ _ (hInput i)
  have ha : ∀ i, Γ ≤ a i ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n := fun i => circleTupleName_mem _ _ _ (hObs i)
  have hRows := (le_inf (le_refl Γ) hObserve).trans_eq
    (markedCircleProductObservationGraph_rows T r n t s x a hTarget hs hTest ha)
  intro i
  have hPoint (j : Fin n) : Γ ≤ (D i j).inputPoint ∈ᴮ circleParamSpace I := bSet.mem_right_of_prod_mem (hInput i j)
  exact namedRecordsFit_of_observation T n (D i) (kind i) (target i) (x i) (hTarget i) (hTargetPoint i) hPoint
    ((hRows.trans inf_le_right).trans (iInf_le _ i))

theorem markedCirclePrefixLearnerGraph_success {I : Type} {Γ : B I} (T orderRel : Name I) (r n : ℕ)
    (D : Fin r → NamedCircleRecords I n) (kind : Fin r → Bool) (target x y : Fin r → Name I)
    (hTarget : ∀ i, Γ ≤ circleTargetName (kind i) (target i) ∈ᴮ markedCircleTargetCarrier T)
    (hTargetPoint : ∀ i, Γ ≤ target i ∈ᴮ circleParamSpace I)
    (hInput : ∀ i j, Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I)
    (hObs : ∀ i j, Γ ≤ (D i j).outputName ∈ᴮ markedCircleLabelCarrier I)
    (hTest : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I)
    (hLabel : ∀ i, Γ ≤ y i ∈ᴮ markedCircleLabelCarrier I)
    (hObserve : Γ ≤ bSet.pair (bSet.pair (circleTupleName r (fun i => circleTargetName (kind i) (target i)))
      (bSet.pair (circleTupleName r (fun i => circleTupleName n (fun j => (D i j).inputName))) (circleTupleName r x)))
      (circleTupleName r (fun i => circleTupleName n (fun j => (D i j).outputName))) ∈ᴮ markedCircleProductObservationGraph T r n)
    (hTruth : Γ ≤ bSet.pair (bSet.pair (circleTupleName r (fun i => circleTargetName (kind i) (target i)))
      (bSet.pair (circleTupleName r (fun i => circleTupleName n (fun j => (D i j).inputName))) (circleTupleName r x)))
      (circleTupleName r y) ∈ᴮ markedCircleProductLabelGraph T r n)
    (hAvailable : ∀ i, Γ ≤ (prefixSignals D i).recognized ⊔ (prefixSignals D i).recorded)
    (hConst : ∀ i, kind i = true → Γ ≤ sharedPrefixHit orderRel (prefixSignals D) (target i))
    (hTrans : ∀ i, kind i = false → Γ ⊓ (prefixSignals D i).recorded ≤
      (truePrefixHit orderRel kind target (prefixSignals D i).outputPoint)ᶜ) :
    let d := markedCircleProductRiskNames T r n
    Γ ≤ successAtValue (markedCirclePrefixLearnerGraph orderRel r n) d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier
      (circleTupleName r (fun i => circleTargetName (kind i) (target i)))
      (circleTupleName r (fun i => circleTupleName n (fun j => (D i j).inputName))) (circleTupleName r x) := by
  let s := fun i => circleTupleName n (fun j => (D i j).inputName)
  let a := fun i => circleTupleName n (fun j => (D i j).outputName)
  let t := fun i => circleTargetName (kind i) (target i)
  have hs : ∀ i, Γ ≤ s i ∈ᴮ markedCircleIIDCarrier I n :=
    fun i => circleTupleName_mem _ _ _ (hInput i)
  have ha : ∀ i, Γ ≤ a i ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n :=
    fun i => circleTupleName_mem _ _ _ (hObs i)
  have hLabels := (le_inf (le_refl Γ) hTruth).trans_eq
    (markedCircleProductLabelGraph_rows T r n t s x y hTarget hs hTest hLabel)
  have hFit (i : Fin r) : (prefixSignals D i).Fits Γ (kind i) (target i) :=
    namedCircleSignalOfRecords_fits (namedProductRecordsFit_of_observation T r n D kind target x hTarget hTargetPoint
      hInput hObs hTest hObserve i) _
  have hPred : Γ ≤ circleTupleName r (fun i => prefixPredictionName orderRel D i (x i)) =ᴮ circleTupleName r y :=
    circleTupleName_congr r _ _ (fun i => prefixPredictionName_eq_trueLabel T (markedCircleIIDCarrier I n) orderRel D
      kind target i (s i) (x i) (y i) (hTest i) hFit (hAvailable i) (hConst i) (hTrans i)
      ((hLabels.trans inf_le_right).trans (iInf_le _ i)))
  have hRule := markedCirclePrefixLearnerGraph_records orderRel D x hInput hObs hTest
  have hCorrect := bSet.mem_congr (bSet.pair_congr bSet.bv_refl hPred) bSet.bv_refl hRule
  exact le_iSup_of_le (circleTupleName r a) (le_inf (circleTupleName_mem _ _ _ ha)
    (le_iSup_of_le (circleTupleName r y) (le_inf (circleTupleName_mem _ _ _ hLabel)
      (le_inf (le_inf hObserve hTruth) hCorrect))))

#print axioms markedCirclePrefixLearnerGraph_success

end A4MarkedCircle
