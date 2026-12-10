import A4NamedCircleProbabilityPushforward
import A4NamedCircleProbabilityTransport
import A4NamedCircleTargets

/-! The marked-circle probability is the pushforward of the internal
completed binary probability through the actual reading decoder. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4RationalCovers
open MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
abbrev StreamReading (I : Type) := BinaryReading I

theorem namedMarkedCircleInput_constTag {I : Type} (k : Fin 3) (f : Sample I → G) (hf : Measurable f) :
    (⊤ : Algebra I) ≤ namedMarkedCircleInput (fun ω => (k,f ω)) (measurable_const.prodMk hf) =ᴮ
      bSet.pair (bSet.of_nat k.val) (namedCircleParam f hf) :=
  bSet.pair_congr (tagName_const k.val) bSet.bv_refl

theorem namedMarkedCircleInput_mem {I : Type} (f : Sample I → Input) (hf : Measurable f) :
    (⊤ : Algebra I) ≤ namedMarkedCircleInput f hf ∈ᴮ markedCircleInputCarrier I :=
  bSet.prod_mem (tagName_mem_of_range _ _ (fun ω => (f ω).1.isLt))
    (namedCircleParam_mem (fun ω => (f ω).2) (measurable_snd.comp hf))

private def sourceName {I : Type} (F : StreamReading I) : Name I := binaryReadingName F

private def resultName {I : Type} (F : StreamReading I) : Name I :=
  namedMarkedCircleInput (fairMarkedCircle ∘ F.val) (fairMarkedCircle_measurePreserving.measurable.comp F.property)

/-- The named decoding function includes all measurable binary readings. -/
def markedCircleDecodeGraph (I : Type) : Name I :=
  binaryReadingDecodeGraph (resultName (I := I))

theorem decodeGraph_mem_reading {I : Type} (F : StreamReading I) :
    (⊤ : Algebra I) ≤ bSet.pair (sourceName F) (resultName F) ∈ᴮ markedCircleDecodeGraph I :=
  binaryReadingDecodeGraph_mem _ F

private theorem decodeGraph_result_congr {I : Type} (F H : StreamReading I) :
    (binaryReadingName F =ᴮ binaryReadingName H) ≤ resultName F =ᴮ resultName H := by
  let Γ := (binaryReadingName F =ᴮ binaryReadingName H)
  obtain ⟨A,hA,hEvent⟩ := Γ.property
  have he : (ofSet A hA : Algebra I) = Γ := Subtype.ext hEvent
  have hRead := readings_agree_on (sourceName F) (sourceName H)
    (measurableBinaryName_reads F.val F.property) (measurableBinaryName_reads H.val H.property) hA he.le
  change Γ ≤ _
  rw [← he]
  exact namedMarkedCircleInput_eq_of_ae_on _ _ _ _ hA
    (hRead.mono (fun _ hω hIn => congrArg fairMarkedCircle (hω hIn)))

/-- The decoder is total on the internal binary carrier and has unique
named marked-circle outputs. -/
theorem markedCircleDecodeGraph_is_function (I : Type) :
    (⊤ : Algebra I) ≤ bSet.is_function (binaryCarrier I) (markedCircleInputCarrier I) (markedCircleDecodeGraph I) :=
  binaryReadingDecodeGraph_is_function _ _ (fun _ => namedMarkedCircleInput_mem _ _) decodeGraph_result_congr

/-- Pullback of a marked-circle event to the internal binary sample space. -/
def markedCirclePreimage {I : Type} (T : Name I) : Name I := binaryDecoderPreimage (markedCircleDecodeGraph I) T

theorem markedCirclePreimage_mem {I : Type} (T x : Name I) :
    (x ∈ᴮ markedCirclePreimage T) = (x ∈ᴮ binaryCarrier I) ⊓ ⨆ y : Name I,
      (y ∈ᴮ T) ⊓ (bSet.pair x y ∈ᴮ markedCircleDecodeGraph I) :=
  binaryDecoderPreimage_mem (markedCircleDecodeGraph I) T x

/-- The pullback membership test agrees with membership of the decoded point. -/
theorem markedCirclePreimage_mem_reading {I : Type} (T : Name I) (F : StreamReading I) :
    (sourceName F ∈ᴮ markedCirclePreimage T) = (resultName F ∈ᴮ T) :=
  binaryDecoderPreimage_mem_of_output T (measuredBinaryPoint_mem_carrier F.val F.property)
    (decodeGraph_mem_reading F) ((markedCircleDecodeGraph_is_function I).trans (inf_le_left.trans inf_le_left))

theorem markedCirclePreimage_congr {I : Type} {Γ : Algebra I} {S T : Name I}
    (h : Γ ≤ S =ᴮ T) : Γ ≤ markedCirclePreimage S =ᴮ markedCirclePreimage T :=
  binaryDecoderPreimage_congr (markedCircleDecodeGraph I) h

/-- The completed measurable events of the marked-circle marginal. -/
def markedCircleCompletedFamily (I : Type) : Name I :=
  binaryPushforwardCompletedFamily (markedCircleInputCarrier I) (markedCircleDecodeGraph I)

theorem markedCircleCompletedFamily_mem {I : Type} (T : Name I) :
    (T ∈ᴮ markedCircleCompletedFamily I) = (T ⊆ᴮ markedCircleInputCarrier I) ⊓
      (markedCirclePreimage T ∈ᴮ binaryCompletedFamily I) :=
  binaryPushforwardCompletedFamily_mem _ _ _

/-- The actual typed graph of the completed marked-circle shared marginal. -/
def markedCircleCompletedProbabilityGraph (I : Type) : Name I :=
  binaryPushforwardCompletedProbabilityGraph (markedCircleInputCarrier I) (markedCircleDecodeGraph I)

theorem markedCircleCompletedProbabilityGraph_pair {I : Type} (S p : Name I) :
    (bSet.pair S p ∈ᴮ markedCircleCompletedProbabilityGraph I) =
      (bSet.pair S p ∈ᴮ bSet.prod (markedCircleCompletedFamily I) (dedekindCutSpace I)) ⊓
        (bSet.pair (markedCirclePreimage S) p ∈ᴮ completedBinaryProbabilityGraph I) :=
  binaryPushforwardCompletedProbabilityGraph_pair _ _ _ _

/-- The probability is defined uniquely on the internal completed family. -/
theorem markedCircleCompletedProbabilityGraph_is_function (I : Type) :
    (⊤ : Algebra I) ≤ bSet.is_function (markedCircleCompletedFamily I) (dedekindCutSpace I)
      (markedCircleCompletedProbabilityGraph I) :=
  binaryPushforwardCompletedProbabilityGraph_is_function _ _

/-- The marked-circle null family is obtained by pulling back to a coded
binary null set. -/
def markedCircleNullFamily (I : Type) : Name I :=
  binaryPushforwardNullFamily (markedCircleInputCarrier I) (markedCircleDecodeGraph I)

theorem markedCircleNullFamily_mem {I : Type} (T : Name I) :
    (T ∈ᴮ markedCircleNullFamily I) = (T ⊆ᴮ markedCircleInputCarrier I) ⊓
      randomCodedNull (markedCirclePreimage T) :=
  binaryPushforwardNullFamily_mem _ _ _

#print axioms markedCircleDecodeGraph_is_function
#print axioms markedCirclePreimage_mem_reading
#print axioms markedCircleCompletedProbabilityGraph_is_function
#print axioms markedCircleNullFamily_mem

end A4MarkedCircle
