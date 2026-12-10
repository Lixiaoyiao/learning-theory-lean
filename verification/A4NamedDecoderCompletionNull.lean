import A4NamedCircleCompletionExact
import A4NamedCircleIIDCompletionExact

/-! The old decoder and its canonical completion have the same full
named null ideal, including arbitrary non-Borel subsets. -/

open LeanPapers.DirectSums.Risk A4Probability A4CodedNull A4RationalCovers A4BooleanReal A4CH
open A4MarkedCircle
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem decodedPreimage_empty {I : Type} (g : Name I) :
    (⊤ : B I) ≤ binaryDecoderPreimage g ∅ =ᴮ (∅ : Name I) := by
  apply namedEvent_eq_of_mem
  intro z
  rw [binaryDecoderPreimage_mem]
  have h (x : Name I) : (x ∈ᴮ (∅ : Name I)) = (⊥ : B I) :=
    le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  simp only [h,bot_inf_eq,inf_bot_eq,iSup_const]

private theorem agrees_empty_off_self {I : Type} {D : B I} (U : Name I) :
    D ≤ namedAgreesOff U ∅ U := by
  apply le_iInf
  intro z
  rw [← _root_.deduction]
  apply le_inf
  · rw [← _root_.deduction]
    exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le |>.trans bot_le
  · rw [← _root_.deduction]
    exact (bSet.bot_of_mem_empty inf_le_right).trans bot_le

set_option maxHeartbeats 1400000 in
/-- An old pushforward null name has a genuine zero row in the old
completed probability graph. -/
theorem binaryPushforwardCompletedProbabilityGraph_zero_of_null {I : Type} {D : B I}
    (X g U : Name I) (hg : D ≤ bSet.is_function (binaryCarrier I) X g)
    (hU : D ≤ U ∈ᴮ binaryPushforwardNullFamily X g) :
    D ≤ bSet.pair U (checkedCut 0) ∈ᴮ binaryPushforwardCompletedProbabilityGraph X g := by
  let E : SectionData I := ⟨∅,MeasurableSet.empty⟩
  have hS : D ≤ U ⊆ᴮ X := (hU.trans_eq (binaryPushforwardNullFamily_mem X g U)).trans inf_le_left
  have hE : D ≤ binaryDecoderPreimage g ∅ =ᴮ namedBinarySection E.val E.property :=
    bSet.bv_trans (le_top.trans (decodedPreimage_empty g)) (bSet.bv_symm (le_top.trans (namedBinarySection_empty I).ge))
  have hp := binaryPushforwardCompletedProbabilityGraph_of_null_patch X g U ∅ U E hg hS hE hU (agrees_empty_off_self U)
  have h0 : D ≤ namedSectionDataProbability E =ᴮ checkedCut 0 := by
    change D ≤ namedBinarySectionProbability (∅ : Set (Sample I × Stream)) MeasurableSet.empty =ᴮ checkedCut 0
    rw [(namedBinarySectionProbability_unit I).1]
    exact le_top.trans (by simpa only [Rat.cast_zero] using measurableRationalCut_const_rat (I := I) 0)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl h0) bSet.bv_refl hp

set_option maxHeartbeats 1500000 in
/-- Exact equality of completed probability graphs identifies their
entire outer-null ideals, not just the sets of Borel measure zero. -/
theorem decoderCompletedNull_eq_canonical_of_graph {I : Type} {Γ : B I}
    (X σ decoder : Name I) {g n : Name I}
    (hDec : Γ ≤ bSet.is_function (binaryCarrier I) X decoder)
    (μ : NamedProbabilityCutReading Γ X σ g n)
    (he : Γ ≤ binaryPushforwardCompletedProbabilityGraph X decoder =ᴮ μ.completion.graph) :
    Γ ≤ binaryPushforwardNullFamily X decoder =ᴮ namedBorelOuterNull X σ μ.mass := by
  let C := μ.completion
  let Z := binaryPushforwardNullFamily X decoder
  let N := namedBorelOuterNull X σ μ.mass
  let F := namedCompletedFamily X σ N
  let GG := binaryPushforwardCompletedProbabilityGraph X decoder
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro U
    let D := Γ ⊓ (U ∈ᴮ Z)
    have hG : D ≤ bSet.pair U (checkedCut 0) ∈ᴮ GG :=
      binaryPushforwardCompletedProbabilityGraph_zero_of_null X decoder U (inf_le_left.trans hDec) inf_le_right
    have hCanon : D ≤ bSet.pair U (checkedCut 0) ∈ᴮ C.graph :=
      bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) hG
    have hZero : D ≤ bihimp (U ∈ᴮ N) ((checkedCut 0 : Name I) =ᴮ checkedCut 0) :=
      (le_inf inf_le_left hCanon).trans (C.is_probability.null_iff U (checkedCut 0))
    exact (le_inf le_rfl bSet.bv_refl).trans (le_bihimp_iff.mp hZero).2
  · apply namedEvent_subset_of_mem
    intro U
    let D := Γ ⊓ (U ∈ᴮ N)
    have hU : D ≤ U ∈ᴮ F := namedBorelOuterNull_in_completion μ inf_le_left inf_le_right
    have hp : D ≤ bSet.pair U (C.reading.mass U) ∈ᴮ C.graph :=
      (le_inf inf_le_left hU).trans (C.reading.lookup U)
    have hZero : D ≤ C.reading.mass U =ᴮ checkedCut 0 :=
      (le_inf le_rfl inf_le_right).trans (le_bihimp_iff.mp
        ((le_inf inf_le_left hU).trans (C.reading.null_iff U))).1
    have hG : D ≤ bSet.pair U (C.reading.mass U) ∈ᴮ GG :=
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans he)) hp
    let q : Name I := measurableRationalCutName (fun _ : Sample I => (0 : ℝ)) measurable_const
    have hq : (⊤ : B I) ≤ q =ᴮ checkedCut 0 := by
      simpa only [q,Rat.cast_zero] using measurableRationalCut_const_rat (I := I) 0
    exact binaryPushforwardNullFamily_mem_of_probability_zero X decoder U
      (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_trans hZero (bSet.bv_symm (le_top.trans hq)))) bSet.bv_refl hG)

#print axioms decoderCompletedNull_eq_canonical_of_graph

end A4Probability

namespace A4MarkedCircle

theorem markedCircleNullFamily_eq_canonical {I : Type} {Γ : B I}
    (μ : NamedProbabilityCutReading Γ (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) :
    Γ ≤ markedCircleNullFamily I =ᴮ
      namedBorelOuterNull (markedCircleInputCarrier I) (circleTaggedBorel I 3) μ.mass :=
  decoderCompletedNull_eq_canonical_of_graph (markedCircleInputCarrier I) (circleTaggedBorel I 3)
    (markedCircleDecodeGraph I) (le_top.trans (markedCircleDecodeGraph_is_function I)) μ
    (markedCircleCompletedProbabilityGraph_eq_canonical μ)

private theorem markedCircleIIDNullFamily_eq_of_completedGraph {I : Type} (r : ℕ) {X : Name I}
    (hX : X = markedCircleIIDCarrier I r) {g n : Name I}
    (μ : NamedProbabilityCutReading (⊤ : B I) X (namedIidCylinderSigma r X (circleTaggedBorel I 3)) g n)
    (he : (⊤ : B I) ≤ markedCircleIIDProbabilityGraph I r =ᴮ μ.completion.graph) :
    (⊤ : B I) ≤ markedCircleIIDNullFamily I r =ᴮ
      namedBorelOuterNull X (namedIidCylinderSigma r X (circleTaggedBorel I 3)) μ.mass := by
  subst X
  exact decoderCompletedNull_eq_canonical_of_graph (markedCircleIIDCarrier I r)
    (namedIidCylinderSigma r (markedCircleIIDCarrier I r) (circleTaggedBorel I 3))
    (markedCircleIIDDecodeGraph I r) (markedCircleIIDDecodeGraph_is_function I r) μ he

theorem markedCircleIIDNullFamily_eq_canonical {I : Type}
    (μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I))
    (P : NamedIidProductSeries μ) (r : ℕ) :
    (⊤ : B I) ≤ markedCircleIIDNullFamily I r =ᴮ namedBorelOuterNull
      (namedIidCarrier r (markedCircleInputCarrier I))
      (namedIidCylinderSigma r (namedIidCarrier r (markedCircleInputCarrier I)) (circleTaggedBorel I 3))
      (P.reading r).mass :=
  markedCircleIIDNullFamily_eq_of_completedGraph r (markedCircleIIDCarrier_eq I r).symm (P.reading r)
    (markedCircleIIDCompletion_eq_canonical μ P r).2

#print axioms markedCircleNullFamily_eq_canonical
#print axioms markedCircleIIDNullFamily_eq_canonical

end A4MarkedCircle

