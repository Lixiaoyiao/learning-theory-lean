import A4NamedCircleIIDBorelLaw

/-! The marked-circle IID sampler's first input and nonempty tail
come from two independent fair streams, with the tail using the
same decoder as the original shorter IID sampler. -/

open LeanPapers.DirectSums.Risk
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4CH A4Borel
open Set MeasureTheory Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

open private streamUncurry from A4NamedCircleProbabilityIIDTransport
open private measurable_iid_reading from A4NamedCircleProbabilityIID
open private resultName sourceName from A4NamedCircleProbability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def iidStreamEquiv (n : ℕ) : Stream ≃ᵐ (Fin (n+1) → Stream) :=
  (streamUncurry n).trans (MeasurableEquiv.curry (Fin (n+1)) ℕ Bool)

private def headTailStreams (n : ℕ) (w : Stream) : Stream × Stream :=
  (fairStreamIID (n+1) w 0, (iidStreamEquiv n).symm (fun i => fairStreamIID (n+1) w i.succ))

private theorem headTailStreams_mass (n : ℕ) :
    MeasurePreserving (headTailStreams n) fairBinaryRealMeasure
      (fairBinaryRealMeasure.prod fairBinaryRealMeasure) := by
  have hSplit : MeasurePreserving
      (fun a : Fin (n+2) → Stream => (a 0,fun i : Fin (n+1) => a i.succ))
      (Measure.pi (fun _ : Fin (n+2) => fairBinaryRealMeasure))
      (fairBinaryRealMeasure.prod (Measure.pi fun _ : Fin (n+1) => fairBinaryRealMeasure)) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_apply,Fin.succAbove_zero] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => fairBinaryRealMeasure) 0)
  have hEquiv : MeasurePreserving (iidStreamEquiv n) fairBinaryRealMeasure
      (Measure.pi fun _ : Fin (n+1) => fairBinaryRealMeasure) :=
    fairStreamIID_measurePreserving n
  exact ((MeasurePreserving.id fairBinaryRealMeasure).prod hEquiv.symm).comp
    (hSplit.comp (fairStreamIID_measurePreserving (n+1)))

private theorem headTailStreams_tail (n : ℕ) (w : Stream) (i : Fin (n+1)) :
    fairStreamIID n (headTailStreams n w).2 i = fairStreamIID (n+1) w i.succ := by
  exact congrFun ((iidStreamEquiv n).apply_symm_apply (fun i => fairStreamIID (n+1) w i.succ)) i

private def headStreamReading {I : Type} (n : ℕ) (F : BinaryReading I) : BinaryReading I :=
  ⟨fun ω => (headTailStreams n (F.val ω)).1,
    measurable_fst.comp ((headTailStreams_mass n).measurable.comp F.property)⟩

private def tailStreamReading {I : Type} (n : ℕ) (F : BinaryReading I) : BinaryReading I :=
  ⟨fun ω => (headTailStreams n (F.val ω)).2,
    measurable_snd.comp ((headTailStreams_mass n).measurable.comp F.property)⟩

private theorem iidReading_head_tail {I : Type} (n : ℕ) (F : BinaryReading I) :
    namedMarkedCircleIIDReading (n+2) F =
      bSet.pair (resultName (headStreamReading n F)) (namedMarkedCircleIIDReading (n+1) (tailStreamReading n F)) := by
  let head := headStreamReading n F
  let tail := tailStreamReading n F
  let a := fun i : Fin (n+2) => namedMarkedCircleInput (fun ω => fairIIDInput (n+2) (F.val ω) i)
    (measurable_iid_reading (n+2) F i)
  let b := fun i : Fin (n+1) => namedMarkedCircleInput (fun ω => fairIIDInput (n+1) (tail.val ω) i)
    (measurable_iid_reading (n+1) tail i)
  change bSet.pair (resultName head) (circleTupleName (n+1) (a ∘ Fin.succ)) =
    bSet.pair (resultName head) (circleTupleName (n+1) b)
  apply congrArg (bSet.pair (resultName head))
  apply congrArg (circleTupleName (n+1))
  funext i
  change a i.succ = b i
  unfold a b
  congr 1
  funext ω
  change fairMarkedCircle (fairStreamIID (n+1) (F.val ω) i.succ) =
    fairMarkedCircle (fairStreamIID n (headTailStreams n (F.val ω)).2 i)
  rw [headTailStreams_tail]

private def iidHeadTailSection {I : Type} (n : ℕ) (E F : SectionData I) : SectionData I :=
  ⟨(fun z : Sample I × Stream => (z.1,(headTailStreams n z.2).1)) ⁻¹' E.val ∩
    (fun z : Sample I × Stream => (z.1,(headTailStreams n z.2).2)) ⁻¹' F.val,
    (E.property.preimage (measurable_fst.prodMk (measurable_fst.comp ((headTailStreams_mass n).measurable.comp measurable_snd)))).inter
      (F.property.preimage (measurable_fst.prodMk (measurable_snd.comp ((headTailStreams_mass n).measurable.comp measurable_snd))))⟩

private theorem iidHeadTailSection_real {I : Type} (n : ℕ) (E F : SectionData I) (ω : Sample I) :
    fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (iidHeadTailSection n E F).val) =
      fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val) * fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' F.val) := by
  let U := Prod.mk ω ⁻¹' E.val
  let V := Prod.mk ω ⁻¹' F.val
  have hUV : MeasurableSet (U ×ˢ V) := (E.property.preimage (measurable_const.prodMk measurable_id)).prod
    (F.property.preimage (measurable_const.prodMk measurable_id))
  have he : Prod.mk ω ⁻¹' (iidHeadTailSection n E F).val = headTailStreams n ⁻¹' (U ×ˢ V) := rfl
  rw [he,measureReal_def,← Measure.map_apply (headTailStreams_mass n).measurable hUV,
    (headTailStreams_mass n).map_eq,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

private theorem mulMembership {I : Type} (x y U V : Name I) :
    (bSet.pair x y ∈ᴮ bSet.prod U V) = ((x ∈ᴮ U) ⊓ (y ∈ᴮ V)) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

set_option maxHeartbeats 1350000 in
private theorem iidHeadTailPreimage_represents {I : Type} {Γ : B I} (n : ℕ) (U V : Name I)
    (E F : SectionData I)
    (hE : Γ ≤ markedCirclePreimage U =ᴮ namedBinarySection E.val E.property)
    (hF : Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I (n+1)) V =ᴮ namedBinarySection F.val F.property) :
    Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I (n+2)) (bSet.prod U V) =ᴮ
      namedBinarySection (iidHeadTailSection n E F).val (iidHeadTailSection n E F).property := by
  let H := iidHeadTailSection n E F
  apply namedBinarySection_eq_of_measuredPoint_membership _ H bSet.preimage_subset
  intro f hf
  let a : BinaryReading I := ⟨f,hf⟩
  let x := headStreamReading n a
  let y := tailStreamReading n a
  change Γ ⊓ (binaryReadingName a ∈ᴮ binaryDecoderPreimage (markedCircleIIDDecodeGraph I (n+2)) (bSet.prod U V)) =
    Γ ⊓ (measurableBinaryName f hf ∈ᴮ namedBinarySection H.val H.property)
  rw [markedCircleIIDPreimage_mem_reading,iidReading_head_tail,mulMembership,
    ← markedCirclePreimage_mem_reading U x,← markedCircleIIDPreimage_mem_reading (n+1) V y,
    namedBinarySection_mem_measuredPoint]
  let S := binaryReadingName x
  let T := binaryReadingName y
  change Γ ⊓ ((S ∈ᴮ markedCirclePreimage U) ⊓ (T ∈ᴮ binaryDecoderPreimage (markedCircleIIDDecodeGraph I (n+1)) V)) = _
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

/-- Exact native measure of the old IID graph's rectangle with a
nonempty tail, for arbitrary represented Borel operands. -/
theorem markedCircleIIDHeadTail_native_row {I : Type} {Γ : B I} (n : ℕ) (U V : Name I)
    (E F : SectionData I)
    (hSub : Γ ≤ bSet.prod U V ⊆ᴮ markedCircleIIDCarrier I (n+2))
    (hE : Γ ≤ markedCirclePreimage U =ᴮ namedBinarySection E.val E.property)
    (hF : Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I (n+1)) V =ᴮ namedBinarySection F.val F.property) :
    ∃ H : SectionData I,
      (Γ ≤ bSet.pair (bSet.prod U V) (namedBinarySectionProbability H.val H.property) ∈ᴮ
        markedCircleIIDProbabilityGraph I (n+2)) ∧
      (∀ ω : Sample I, fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' H.val) =
        fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val) * fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' F.val)) :=
  ⟨iidHeadTailSection n E F,
    binaryPushforwardProbabilityGraph_of_represented_section _ _ _ _ hSub
      (iidHeadTailPreimage_represents n U V E F hE hF),
    iidHeadTailSection_real n E F⟩

#print axioms markedCircleIIDHeadTail_native_row

end A4MarkedCircle
