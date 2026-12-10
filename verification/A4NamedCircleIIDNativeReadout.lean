import A4NamedCircleBorelMarginal
import A4CHNamedIidMeasureGraph

/-! Native independent-stream readout of every internal Borel cylinder
for the literal marked-circle IID training probability graph. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4RationalCovers A4Borel A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

open private measurable_iid_reading from A4NamedCircleProbabilityIID
open private sourceName resultName from A4NamedCircleProbability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def iidStreams : (n : ℕ) → Stream → Fin n → Stream
  | 0, _ => Fin.elim0
  | n+1, w => fairStreamIID n w

private theorem iidStreams_measurePreserving (n : ℕ) :
    MeasurePreserving (iidStreams n) fairBinaryRealMeasure (Measure.pi fun _ : Fin n => fairBinaryRealMeasure) := by
  cases n with
  | succ n => exact fairStreamIID_measurePreserving n
  | zero =>
    have hm : Measurable (iidStreams 0) := measurable_const
    refine ⟨hm,?_⟩
    ext S hS
    rw [Measure.map_apply hm hS]
    rcases S.eq_empty_or_nonempty with hS | ⟨x,hx⟩
    · simp only [hS,preimage_empty,measure_empty]
    · have he : S = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      simp only [he,preimage_univ,measure_univ]

private def iidCoordinateReading {I : Type} (n : ℕ) (F : BinaryReading I) (i : Fin n) :
    BinaryReading I :=
  ⟨fun ω => iidStreams n (F.val ω) i,
    (measurable_pi_apply i).comp ((iidStreams_measurePreserving n).measurable.comp F.property)⟩

private theorem iidReading_encode_tuple {I : Type} (n : ℕ) (F : BinaryReading I) :
    namedMarkedCircleIIDReading n F =
      atomicTupleName n (fun i => resultName (iidCoordinateReading n F i)) := by
  have h : ∀ i : Fin n, namedMarkedCircleInput (fun ω => fairIIDInput n (F.val ω) i)
      (measurable_iid_reading n F i) = resultName (iidCoordinateReading n F i) := by
    intro i
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  unfold namedMarkedCircleIIDReading
  rw [show (fun i : Fin n => namedMarkedCircleInput (fun ω => fairIIDInput n (F.val ω) i)
    (measurable_iid_reading n F i)) = _ from funext h]
  generalize (fun i : Fin n => resultName (iidCoordinateReading n F i)) = a
  clear h F
  induction n with
  | zero => rfl
  | succ n ih =>
    change bSet.pair (a 0) (circleTupleName n (a ∘ Fin.succ)) =
      bSet.pair (a 0) (atomicTupleName n (a ∘ Fin.succ))
    rw [ih]

private def iidCylinderSection {I : Type} (n : ℕ) (E : Fin n → SectionData I) : SectionData I :=
  ⟨⋂ i : Fin n, (fun z : Sample I × Stream => (z.1,iidStreams n z.2 i)) ⁻¹' (E i).val,
    MeasurableSet.iInter fun i => (E i).property.preimage (measurable_fst.prodMk
      ((measurable_pi_apply i).comp ((iidStreams_measurePreserving n).measurable.comp measurable_snd)))⟩

private theorem iidCylinderSection_real {I : Type} (n : ℕ) (E : Fin n → SectionData I) (ω : Sample I) :
    fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (iidCylinderSection n E).val) =
      ∏ i : Fin n, fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (E i).val) := by
  let S (i : Fin n) : Set Stream := Prod.mk ω ⁻¹' (E i).val
  have hS (i : Fin n) : MeasurableSet (S i) := (E i).property.preimage (measurable_const.prodMk measurable_id)
  have hPi : MeasurableSet (Set.pi univ S) := MeasurableSet.pi (Set.to_countable _) (fun i _ => hS i)
  have he : Prod.mk ω ⁻¹' (iidCylinderSection n E).val = iidStreams n ⁻¹' Set.pi univ S := by
    ext w
    simp [iidCylinderSection,S,Set.mem_pi]
  rw [he,measureReal_def,← Measure.map_apply (iidStreams_measurePreserving n).measurable hPi,
    (iidStreams_measurePreserving n).map_eq,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

private theorem iidCylinderPreimage_realizes {I : Type} {Γ : B I} (n : ℕ) (U : Fin n → Name I)
    (E : Fin n → SectionData I)
    (hE : ∀ i, Γ ≤ markedCirclePreimage (U i) =ᴮ namedBinarySection (E i).val (E i).property) :
    Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n)
      (namedIidCylinderEvent n (markedCircleIIDCarrier I n) U) =ᴮ
      namedBinarySection (iidCylinderSection n E).val (iidCylinderSection n E).property := by
  let Z := markedCircleIIDCarrier I n
  let W := namedIidCylinderEvent n Z U
  let H := iidCylinderSection n E
  apply namedBinarySection_eq_of_measuredPoint_membership _ H bSet.preimage_subset
  intro f hf
  let F : BinaryReading I := ⟨f,hf⟩
  change Γ ⊓ (binaryReadingName F ∈ᴮ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) W) =
    Γ ⊓ (measurableBinaryName f hf ∈ᴮ namedBinarySection H.val H.property)
  rw [markedCircleIIDPreimage_mem_reading,namedRelativeInter_mem,
    top_unique (namedMarkedCircleIIDReading_mem n F),top_inf_eq,top_inf_eq,iidReading_encode_tuple,namedIidCylinder_mem_tuple,
    namedBinarySection_mem_measuredPoint]
  let S (i : Fin n) : Set (Sample I) :=
    (fun ω => (ω,(iidCoordinateReading n F i).val ω)) ⁻¹' (E i).val
  have hS (i : Fin n) : MeasurableSet (S i) :=
    (E i).property.preimage (measurable_id.prodMk (iidCoordinateReading n F i).property)
  have hWhole : (fun ω => (ω,f ω)) ⁻¹' H.val = ⋂ i : Fin n, S i := by
    ext ω
    simp [H,iidCylinderSection,S,iidCoordinateReading,F]
  rw [ofSet_congr hWhole _ (MeasurableSet.iInter hS),ofSet_iInter S hS]
  have hAt (i : Fin n) :
      Γ ⊓ (resultName (iidCoordinateReading n F i) ∈ᴮ U i) = Γ ⊓ ofSet (S i) (hS i) := by
    rw [← markedCirclePreimage_mem_reading]
    let A := sourceName (iidCoordinateReading n F i)
    have hRight : (A ∈ᴮ namedBinarySection (E i).val (E i).property) = ofSet (S i) (hS i) :=
      namedBinarySection_mem_measuredPoint (E i).val (E i).property
        (iidCoordinateReading n F i).val (iidCoordinateReading n F i).property
    rw [← hRight]
    exact le_antisymm
      (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (hE i)) inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (hE i))) inf_le_right))
  apply le_antisymm
  · apply le_inf inf_le_left
    exact le_iInf (fun i => (le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans
      ((hAt i).le.trans inf_le_right))
  · apply le_inf inf_le_left
    exact le_iInf (fun i => (le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans
      ((hAt i).ge.trans inf_le_right))

set_option maxHeartbeats 1800000 in
/-- All named Borel cylinders have an actual IID probability lookup.
The marginal rows have measurable binary representatives, and the
IID row reads their native independent product on every parameter. -/
theorem markedCircleIIDCylinder_native_readout {I : Type} {Γ : B I} (n : ℕ) (U : Fin n → Name I)
    (hU : ∀ i, Γ ≤ U i ∈ᴮ circleTaggedBorel I 3) :
    ∃ E : Fin n → SectionData I, ∃ H : SectionData I,
      (∀ i, Γ ≤ bSet.pair (U i) (namedBinarySectionProbability (E i).val (E i).property) ∈ᴮ
        markedCircleCompletedProbabilityGraph I) ∧
      (Γ ≤ bSet.pair (namedIidCylinderEvent n (markedCircleIIDCarrier I n) U)
        (namedBinarySectionProbability H.val H.property) ∈ᴮ markedCircleIIDProbabilityGraph I n) ∧
      (∀ ω : Sample I, fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' H.val) =
        ∏ i : Fin n, fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (E i).val)) := by
  have hb (i : Fin n) : Γ ≤ markedCirclePreimage (U i) ∈ᴮ measuredSectionFamily I :=
    bSet.mem_congr bSet.bv_refl (le_top.trans (binaryBorel_eq_measuredSectionFamily I))
      (markedCircleBorel_preimage (hU i))
  choose E hE using fun i => measuredSectionFamily_represents (hb i)
  let H := iidCylinderSection n E
  refine ⟨E,H,?_,?_,iidCylinderSection_real n E⟩
  · intro i
    have hSub : Γ ≤ U i ⊆ᴮ markedCircleInputCarrier I :=
      ((hU i).trans_eq (generatedBorelName_mem _ _ _)).trans inf_le_left
    exact binaryPushforwardProbabilityGraph_of_represented_section _ _ (U i) (E i) hSub (hE i)
  · let Z := markedCircleIIDCarrier I n
    let W := namedIidCylinderEvent n Z U
    have hSub : Γ ≤ W ⊆ᴮ Z := by
      apply namedEvent_subset_of_mem
      intro z
      rw [namedRelativeInter_mem]
      exact inf_le_right.trans inf_le_left
    exact binaryPushforwardProbabilityGraph_of_represented_section Z (markedCircleIIDDecodeGraph I n) W H hSub
      (iidCylinderPreimage_realizes n U E hE)

#print axioms markedCircleIIDCylinder_native_readout

end A4MarkedCircle
