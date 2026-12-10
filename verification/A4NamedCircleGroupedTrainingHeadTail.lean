import A4NamedCircleGroupedTrainingBorel
import A4NamedCircleIIDBorelUniqueness

/-! Decompose the original grouped decoder into its actual first
task and its independent remaining task stream. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4CH A4Borel
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

open private fairTaskStreams productReading_measurable from A4NamedCircleProductProbability
open private measurable_iid_reading from A4NamedCircleProbabilityIID
open private headTailStreams headTailStreams_tail headStreamReading tailStreamReading
  iidHeadTailSection iidHeadTailSection_real from A4NamedCircleIIDHeadTail

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

private theorem groupedReading_head_tail {I : Type} (r n : ℕ) (F : BinaryReading I) :
    namedMarkedCircleProductTrainReading (r+2) n F =
      bSet.pair (namedMarkedCircleIIDReading n (headStreamReading r F))
        (namedMarkedCircleProductTrainReading (r+1) n (tailStreamReading r F)) := by
  let head := headStreamReading r F
  let tail := tailStreamReading r F
  let a (i : Fin (r+2)) := circleTupleName n (fun j => namedMarkedCircleInput
    (fun ω => fairMarkedCircleProductTrain (r+2) n (F.val ω) i j) (productReading_measurable (r+2) n F i j))
  let b (i : Fin (r+1)) := circleTupleName n (fun j => namedMarkedCircleInput
    (fun ω => fairMarkedCircleProductTrain (r+1) n (tail.val ω) i j) (productReading_measurable (r+1) n tail i j))
  change bSet.pair (namedMarkedCircleIIDReading n head) (circleTupleName (r+1) (a ∘ Fin.succ)) =
    bSet.pair (namedMarkedCircleIIDReading n head) (circleTupleName (r+1) b)
  apply congrArg (bSet.pair (namedMarkedCircleIIDReading n head))
  apply congrArg (circleTupleName (r+1))
  funext i
  change a i.succ = b i
  apply congrArg (circleTupleName n)
  funext j

  congr 1
  funext ω
  change fairIIDInput n (fairStreamIID (r+1) (F.val ω) i.succ) j =
    fairIIDInput n (fairStreamIID r (headTailStreams r (F.val ω)).2 i) j
  rw [headTailStreams_tail]

private theorem mulMembership {I : Type} (x y U V : Name I) :
    (bSet.pair x y ∈ᴮ bSet.prod U V) = ((x ∈ᴮ U) ⊓ (y ∈ᴮ V)) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

set_option maxHeartbeats 1350000 in
private theorem groupedHeadTailPreimage_represents {I : Type} {Γ : B I} (r n : ℕ) (U V : Name I)
    (E F : SectionData I)
    (hE : Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) U =ᴮ namedBinarySection E.val E.property)
    (hF : Γ ≤ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I (r+1) n) V =ᴮ namedBinarySection F.val F.property) :
    Γ ≤ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I (r+2) n) (bSet.prod U V) =ᴮ
      namedBinarySection (iidHeadTailSection r E F).val (iidHeadTailSection r E F).property := by
  let H := iidHeadTailSection r E F
  apply namedBinarySection_eq_of_measuredPoint_membership _ H bSet.preimage_subset
  intro f hf
  let a : BinaryReading I := ⟨f,hf⟩
  let x := headStreamReading r a
  let y := tailStreamReading r a
  change Γ ⊓ (binaryReadingName a ∈ᴮ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I (r+2) n) (bSet.prod U V)) =
    Γ ⊓ (measurableBinaryName f hf ∈ᴮ namedBinarySection H.val H.property)
  rw [markedCircleProductTrainPreimage_mem_reading,groupedReading_head_tail,mulMembership,
    ← markedCircleIIDPreimage_mem_reading n U x,← markedCircleProductTrainPreimage_mem_reading (r+1) n V y,
    namedBinarySection_mem_measuredPoint]
  let S := binaryReadingName x
  let T := binaryReadingName y
  change Γ ⊓ ((S ∈ᴮ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) U) ⊓ (T ∈ᴮ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I (r+1) n) V)) = _
  have hx := namedBinarySection_mem_measuredPoint E.val E.property x.val x.property
  have hy := namedBinarySection_mem_measuredPoint F.val F.property y.val y.property
  change (S ∈ᴮ namedBinarySection E.val E.property) = _ at hx
  change (T ∈ᴮ namedBinarySection F.val F.property) = _ at hy
  rw [show ofSet ((fun ω => (ω,f ω)) ⁻¹' H.val) _ =
      (S ∈ᴮ namedBinarySection E.val E.property) ⊓ (T ∈ᴮ namedBinarySection F.val F.property) from by
    rw [hx,hy,← ofSet_inter]
    rfl]
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hE) (inf_le_right.trans inf_le_left))
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hF) (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_inf
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hE)) (inf_le_right.trans inf_le_left))
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hF)) (inf_le_right.trans inf_le_right)))

theorem markedCircleGroupedHeadTail_native_row {I : Type} {Γ : B I} (r n : ℕ) (U V : Name I)
    (E F : SectionData I)
    (hSub : Γ ≤ bSet.prod U V ⊆ᴮ markedCircleProductTrainCarrier I (r+2) n)
    (hE : Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) U =ᴮ namedBinarySection E.val E.property)
    (hF : Γ ≤ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I (r+1) n) V =ᴮ namedBinarySection F.val F.property) :
    ∃ H : SectionData I,
      (Γ ≤ bSet.pair (bSet.prod U V) (namedBinarySectionProbability H.val H.property) ∈ᴮ
        markedCircleProductTrainProbabilityGraph I (r+2) n) ∧
      (∀ ω : Sample I, fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' H.val) =
        fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val) * fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' F.val)) :=
  ⟨iidHeadTailSection r E F,
    binaryPushforwardProbabilityGraph_of_represented_section _ _ _ _ hSub
      (groupedHeadTailPreimage_represents r n U V E F hE hF),
    iidHeadTailSection_real r E F⟩

#print axioms markedCircleGroupedHeadTail_native_row
end A4MarkedCircle

