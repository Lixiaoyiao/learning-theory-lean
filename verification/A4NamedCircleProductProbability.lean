import A4NamedCircleProbabilitySectionBridge
import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleProductOuter

/-! Actual sampling and completed probability for the marked-circle product.
The outer tuple indexes tasks and its inner tuples index training draws. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4RationalCovers
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def fairTaskStreams : (r : ℕ) → Stream → Fin r → Stream
  | 0, _ => Fin.elim0
  | r+1, w => fairStreamIID r w

private theorem fairTaskStreams_measurePreserving (r : ℕ) :
    MeasurePreserving (fairTaskStreams r) fairBinaryRealMeasure
      (Measure.pi (fun _ : Fin r => fairBinaryRealMeasure)) := by
  cases r with
  | succ r => exact fairStreamIID_measurePreserving r
  | zero =>
    have hm : Measurable (fairTaskStreams 0) := measurable_const
    refine ⟨hm,?_⟩
    ext S hS
    rw [Measure.map_apply hm hS]
    rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp only [h,preimage_empty,measure_empty]
    · have he : S = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      simp only [he,preimage_univ,measure_univ]

/-- `n` is the actual number of training points in each of the `r` tasks. -/
abbrev markedCircleProductTrainLaw (r n : ℕ) : Measure (Fin r → Fin n → Input) :=
  Measure.pi (fun _ : Fin r => Measure.pi (fun _ : Fin n => inputLaw dyadicWeights))

/-- Decode one fair stream into all independent training draws of the product. -/
def fairMarkedCircleProductTrain (r n : ℕ) (w : Stream) (i : Fin r) : Fin n → Input :=
  fairIIDInput n (fairTaskStreams r w i)

theorem fairMarkedCircleProductTrain_measurePreserving (r n : ℕ) :
    MeasurePreserving (fairMarkedCircleProductTrain r n) fairBinaryRealMeasure
      (markedCircleProductTrainLaw r n) := by
  let φ (x : Fin r → Stream) (i : Fin r) := fairIIDInput n (x i)
  have hMap : MeasurePreserving φ (Measure.pi (fun _ : Fin r => fairBinaryRealMeasure))
      (markedCircleProductTrainLaw r n) := by
    have hm := (fairIIDInput_measurePreserving n).measurable
    refine ⟨measurable_pi_iff.mpr (fun i => hm.comp (measurable_pi_apply i)),?_⟩
    have h := Measure.infinitePi_map_pi (μ := fun _ : Fin r => fairBinaryRealMeasure)
      (f := fun _ : Fin r => fairIIDInput n) (fun _ => hm)
    simp only [(fairIIDInput_measurePreserving n).map_eq,Measure.infinitePi_eq_pi] at h
    exact h
  exact hMap.comp (fairTaskStreams_measurePreserving r)

/-- The law agrees definitionally with the task-major native training law
used by the checked product-error theorem. -/
theorem fairMarkedCircleProductTrain_measurePreserving_paper (r n : ℕ) :
    MeasurePreserving (fairMarkedCircleProductTrain r (n+1)) fairBinaryRealMeasure
      (productTrainLaw dyadicWeights r n) := fairMarkedCircleProductTrain_measurePreserving r (n+1)

/-- The independent test inputs have the paper's product test law. -/
theorem fairMarkedCircleProductTest_measurePreserving_paper (r : ℕ) :
    MeasurePreserving (fairIIDInput r) fairBinaryRealMeasure (productTestLaw dyadicWeights r) :=
  fairIIDInput_measurePreserving r

/-- A single fair stream supplies independent full training and fresh test
data, in the pairing order used by the paper's iterated risk. -/
def fairMarkedCircleProductJoint (r n : ℕ) (w : Stream) : (Fin r → Fin n → Input) × (Fin r → Input) :=
  let draws := fairStreamIID 1 w
  (fairMarkedCircleProductTrain r n (draws 0),fairIIDInput r (draws 1))

theorem fairMarkedCircleProductJoint_measurePreserving (r n : ℕ) :
    MeasurePreserving (fairMarkedCircleProductJoint r n) fairBinaryRealMeasure
      ((markedCircleProductTrainLaw r n).prod (productTestLaw dyadicWeights r)) :=
  ((fairMarkedCircleProductTrain_measurePreserving r n).prod (fairIIDInput_measurePreserving r)).comp
    ((measurePreserving_finTwoArrow fairBinaryRealMeasure).comp (fairStreamIID_measurePreserving 1))

/-- Training names consist of `r` task rows, each with `n` input names. -/
def markedCircleProductTrainCarrier (I : Type) (r n : ℕ) : Name I :=
  circleTupleCarrier (markedCircleIIDCarrier I n) r

private theorem productReading_measurable {I : Type} (r n : ℕ) (F : BinaryReading I) (i : Fin r) (j : Fin n) :
    Measurable fun ω => fairMarkedCircleProductTrain r n (F.val ω) i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    ((fairMarkedCircleProductTrain_measurePreserving r n).measurable.comp F.property))

/-- Decode every measurable reading using the same nested pairs as the
product learner's observation and label carriers. -/
def namedMarkedCircleProductTrainReading {I : Type} (r n : ℕ) (F : BinaryReading I) : Name I :=
  circleTupleName r (fun i => circleTupleName n (fun j => namedMarkedCircleInput
    (fun ω => fairMarkedCircleProductTrain r n (F.val ω) i j) (productReading_measurable r n F i j)))

theorem namedMarkedCircleProductTrainReading_mem {I : Type} (r n : ℕ) (F : BinaryReading I) :
    (⊤ : Algebra I) ≤ namedMarkedCircleProductTrainReading r n F ∈ᴮ markedCircleProductTrainCarrier I r n :=
  circleTupleName_mem _ _ _ (fun i => circleTupleName_mem _ _ _ (fun j =>
    namedMarkedCircleInput_mem _ (productReading_measurable r n F i j)))

/-- Equality of the entries on a condition gives equality of the tuple names. -/
theorem namedCircleTuple_congr {I : Type} {Γ : Algebra I} (n : ℕ) (a b : Fin n → Name I)
    (h : ∀ i, Γ ≤ a i =ᴮ b i) : Γ ≤ circleTupleName n a =ᴮ circleTupleName n b := by
  induction n with
  | zero => exact le_top.trans bSet.bv_refl
  | succ n ih => exact bSet.pair_congr (h 0) (ih (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i => h i.succ))

private theorem namedMarkedCircleProductTrainReading_congr {I : Type} (r n : ℕ) (F H : BinaryReading I) :
    (binaryReadingName F =ᴮ binaryReadingName H) ≤
      namedMarkedCircleProductTrainReading r n F =ᴮ namedMarkedCircleProductTrainReading r n H := by
  let Γ := (binaryReadingName F =ᴮ binaryReadingName H)
  obtain ⟨A,hA,hEvent⟩ := Γ.property
  have he : (ofSet A hA : Algebra I) = Γ := Subtype.ext hEvent
  have hRead := readings_agree_on (binaryReadingName F) (binaryReadingName H)
    (measurableBinaryName_reads F.val F.property) (measurableBinaryName_reads H.val H.property) hA he.le
  change Γ ≤ _
  rw [← he]
  apply namedCircleTuple_congr
  intro i
  apply namedCircleTuple_congr
  intro j
  exact namedMarkedCircleInput_eq_of_ae_on _ _ _ _ hA
    (hRead.mono (fun _ hω hIn => congrArg (fun w => fairMarkedCircleProductTrain r n w i j) (hω hIn)))

/-- The actual typed sampler graph of the task-major training data. -/
def markedCircleProductTrainDecodeGraph (I : Type) (r n : ℕ) : Name I :=
  binaryReadingDecodeGraph (namedMarkedCircleProductTrainReading (I := I) r n)

theorem markedCircleProductTrainDecodeGraph_is_function (I : Type) (r n : ℕ) :
    (⊤ : Algebra I) ≤ bSet.is_function (binaryCarrier I) (markedCircleProductTrainCarrier I r n)
      (markedCircleProductTrainDecodeGraph I r n) :=
  binaryReadingDecodeGraph_is_function _ _ (namedMarkedCircleProductTrainReading_mem r n)
    (namedMarkedCircleProductTrainReading_congr r n)

theorem markedCircleProductTrainPreimage_mem_reading {I : Type} (r n : ℕ) (T : Name I) (F : BinaryReading I) :
    (binaryReadingName F ∈ᴮ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I r n) T) =
      (namedMarkedCircleProductTrainReading r n F ∈ᴮ T) :=
  binaryDecoderPreimage_mem_of_output T (measuredBinaryPoint_mem_carrier F.val F.property)
    (binaryReadingDecodeGraph_mem _ F)
    ((markedCircleProductTrainDecodeGraph_is_function I r n).trans (inf_le_left.trans inf_le_left))

def markedCircleProductTrainCompletedFamily (I : Type) (r n : ℕ) : Name I :=
  binaryPushforwardCompletedFamily (markedCircleProductTrainCarrier I r n) (markedCircleProductTrainDecodeGraph I r n)

def markedCircleProductTrainProbabilityGraph (I : Type) (r n : ℕ) : Name I :=
  binaryPushforwardCompletedProbabilityGraph (markedCircleProductTrainCarrier I r n) (markedCircleProductTrainDecodeGraph I r n)

def markedCircleProductTrainNullFamily (I : Type) (r n : ℕ) : Name I :=
  binaryPushforwardNullFamily (markedCircleProductTrainCarrier I r n) (markedCircleProductTrainDecodeGraph I r n)

theorem markedCircleProductTrainNullFamily_mem {I : Type} (r n : ℕ) (T : Name I) :
    (T ∈ᴮ markedCircleProductTrainNullFamily I r n) = (T ⊆ᴮ markedCircleProductTrainCarrier I r n) ⊓
      randomCodedNull (binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I r n) T) :=
  binaryPushforwardNullFamily_mem _ _ _

theorem markedCircleProductTrainProbabilityGraph_is_function (I : Type) (r n : ℕ) :
    (⊤ : Algebra I) ≤ bSet.is_function (markedCircleProductTrainCompletedFamily I r n) (dedekindCutSpace I)
      (markedCircleProductTrainProbabilityGraph I r n) :=
  binaryPushforwardCompletedProbabilityGraph_is_function _ _

theorem markedCircleProductTrainSectionProbability_eq_native {I : Type} (r n : ℕ)
    (E : Set (Sample I × (Fin r → Fin n → Input))) (hE : MeasurableSet E) :
    let B := decoderSectionData (fairMarkedCircleProductTrain r n)
      (fairMarkedCircleProductTrain_measurePreserving r n).measurable E hE
    namedBinarySectionProbability B.val B.property =
      measurableRationalCutName (fun ω => (markedCircleProductTrainLaw r n).real (Prod.mk ω ⁻¹' E))
        (measurable_measure_prodMk_left hE).ennreal_toReal :=
  decoderSectionProbability_eq_native _ _ (fairMarkedCircleProductTrain_measurePreserving r n) E hE

#print axioms fairMarkedCircleProductTrain_measurePreserving_paper
#print axioms fairMarkedCircleProductJoint_measurePreserving
#print axioms markedCircleProductTrainDecodeGraph_is_function
#print axioms markedCircleProductTrainPreimage_mem_reading
#print axioms markedCircleProductTrainProbabilityGraph_is_function
#print axioms markedCircleProductTrainSectionProbability_eq_native

end A4MarkedCircle
