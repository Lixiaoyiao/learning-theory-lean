import A4NamedCirclePrefixLearnerSuccess
import A4NamedCircleTrainingGood
import A4NamedCircleTrainingTranslatedGood

/-! The complement of the actual positive-mass and null training events
forces success of the actual learner, when a largest constant is present. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers A4SectionRisk Lattice
open MeasureTheory
open scoped bSet Flypitch Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev I := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra I
private abbrev Name := RandomRationalName I

theorem markedCirclePrefixLearnerGraph_success_outsideBad {Γ : B} (r n : ℕ)
    (D : Fin r → NamedCircleRecords I (n+1)) (kind : Fin r → Bool) (target x y : Fin r → Name)
    (idx : Fin r → smallLebesgueCutFamily.type) (largest : Fin r) (hLargest : kind largest = true)
    (hIndex : ∀ i, kind i = true → Γ ≤ target i =ᴮ smallLebesgueCutFamily.func (idx i))
    (hMax : ∀ i, kind i = true → smallLebesgueCutRank (idx i) ≤ smallLebesgueCutRank (idx largest))
    (hTargetPoint : ∀ i, Γ ≤ target i ∈ᴮ circleParamSpace I)
    (hInput : ∀ i j, Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I)
    (hObs : ∀ i j, Γ ≤ (D i j).outputName ∈ᴮ markedCircleLabelCarrier I)
    (hTest : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I)
    (hLabel : ∀ i, Γ ≤ y i ∈ᴮ markedCircleLabelCarrier I)
    (hObserve : Γ ≤ bSet.pair (bSet.pair (circleTupleName r (fun i => circleTargetName (kind i) (target i)))
      (bSet.pair (circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).inputName))) (circleTupleName r x)))
      (circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).outputName))) ∈ᴮ
        markedCircleProductObservationGraph smallLebesgueCutFamily r (n+1))
    (hTruth : Γ ≤ bSet.pair (bSet.pair (circleTupleName r (fun i => circleTargetName (kind i) (target i)))
      (bSet.pair (circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).inputName))) (circleTupleName r x)))
      (circleTupleName r y) ∈ᴮ markedCircleProductLabelGraph smallLebesgueCutFamily r (n+1)) :
    let z := circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).inputName))
    let d := markedCircleProductRiskNames smallLebesgueCutFamily r (n+1)
    Γ ≤ (z ∈ᴮ markedCircleBadTrainingEvent I n largest)ᶜ →
    Γ ≤ (z ∈ᴮ namedFamilyUnion (prefixTrainException (n := n) (idx largest) target))ᶜ →
    Γ ≤ successAtValue (markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r (n+1))
      d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier
      (circleTupleName r (fun i => circleTargetName (kind i) (target i))) z (circleTupleName r x) := by
  let z := circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).inputName))
  let N := namedFamilyUnion (prefixTrainException (n := n) (idx largest) target)
  let Q := namedFamilyUnion (basicTrainException (I := I) (r := r) (n := n))
  let zero := namedCircleParam (fun _ : I → ℕ → Bool => (0 : G)) measurable_const
  change Γ ≤ (z ∈ᴮ markedCircleBadTrainingEvent I n largest)ᶜ → Γ ≤ (z ∈ᴮ N)ᶜ → _
  intro hBad hSafe
  have ht (i : Fin r) : Γ ≤ circleTargetName (kind i) (target i) ∈ᴮ markedCircleTargetCarrier smallLebesgueCutFamily := by
    cases hi : kind i with
    | true =>
      exact constantTarget_mem _ _ (bSet.mem_congr (bSet.bv_symm (hIndex i hi)) bSet.bv_refl
        (le_top.trans (bSet.mem_mk' smallLebesgueCutFamily (idx i))))
    | false =>
      exact translationTarget_mem _ _ (hTargetPoint i)
  have hFit := namedProductRecordsFit_of_observation smallLebesgueCutFamily r (n+1) D kind target x
    ht hTargetPoint hInput hObs hTest hObserve
  have hBasic : (z ∈ᴮ Q) ≤ (z ∈ᴮ N) :=
    bSet.mem_of_mem_subset (le_top.trans (basicTrainException_union_subset_prefixTrainException_union (n := n) (idx largest) target)) le_rfl
  obtain ⟨hAvail,hRecognized⟩ := namedRecords_available_and_selected_recognized D kind target zero largest hInput hFit hBad
    (hSafe.trans (compl_le_compl hBasic))
  have hSignals (i : Fin r) : (prefixSignals D i).Fits Γ (kind i) (target i) := namedCircleSignalOfRecords_fits (hFit i) zero
  have hLargestSignal : (prefixSignals D largest).Fits Γ true (target largest) := hLargest ▸ hSignals largest
  refine markedCirclePrefixLearnerGraph_success smallLebesgueCutFamily smallLebesgueCutPrefixRelation r (n+1) D kind target x y
    ht hTargetPoint hInput hObs hTest hLabel hObserve hTruth hAvail ?_ ?_
  · intro i hi
    exact sharedPrefixHit_of_recognized_constant (prefixSignals D) largest (idx i) (idx largest) (hMax i hi) hLargestSignal
      hRecognized (hIndex largest hLargest) (hIndex i hi)
  · exact namedRecords_translated_avoids_truePrefix D kind target idx (idx largest) zero hInput hFit hIndex hMax hSafe

#print axioms markedCirclePrefixLearnerGraph_success_outsideBad

end A4MarkedCircle
