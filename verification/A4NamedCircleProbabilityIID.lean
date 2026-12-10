import A4NamedCircleProbability
import A4NamedCircleProbabilityPushforward
import A4NamedCircleProbabilityIIDTransport

/-! The actual typed IID sampler and completed training probability for
nested tuples of inputs to the marked-circle learning experiment. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4RationalCovers
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- Draw the requested number of independent inputs, including zero. -/
def fairIIDInput : (n : ℕ) → Stream → Fin n → Input
  | 0, _ => Fin.elim0
  | n+1, ω => fairMarkedCircleIID n ω

theorem fairIIDInput_measurePreserving (n : ℕ) :
    MeasurePreserving (fairIIDInput n) fairBinaryRealMeasure (Measure.pi fun _ : Fin n => inputLaw dyadicWeights) := by
  cases n with
  | succ n => exact fairMarkedCircleIID_measurePreserving n
  | zero =>
    have hm : Measurable (fairIIDInput 0) := measurable_const
    refine ⟨hm,?_⟩
    ext S hS
    rw [Measure.map_apply hm hS]
    rcases S.eq_empty_or_nonempty with hS | ⟨x,hx⟩
    · simp only [hS,preimage_empty,measure_empty]
    · have he : S = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      simp only [he,preimage_univ,measure_univ]

/-- The training carrier is the requested nested tuple of marked inputs. -/
def markedCircleIIDCarrier (I : Type) (n : ℕ) : Name I := circleTupleCarrier (markedCircleInputCarrier I) n

private theorem measurable_iid_reading {I : Type} (n : ℕ) (F : BinaryReading I) (i : Fin n) :
    Measurable fun ω => fairIIDInput n (F.val ω) i :=
  (measurable_pi_apply i).comp ((fairIIDInput_measurePreserving n).measurable.comp F.property)

/-- The tuple actually decoded from an arbitrary measurable binary reading. -/
def namedMarkedCircleIIDReading {I : Type} (n : ℕ) (F : BinaryReading I) : Name I :=
  circleTupleName n (fun i => namedMarkedCircleInput (fun ω => fairIIDInput n (F.val ω) i)
    (measurable_iid_reading n F i))

private theorem circleTupleName_congr {I : Type} {Γ : Algebra I} (n : ℕ) (a b : Fin n → Name I)
    (h : ∀ i, Γ ≤ a i =ᴮ b i) : Γ ≤ circleTupleName n a =ᴮ circleTupleName n b := by
  induction n with
  | zero => exact le_top.trans bSet.bv_refl
  | succ n ih => exact bSet.pair_congr (h 0) (ih (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i => h i.succ))

theorem namedMarkedCircleIIDReading_mem {I : Type} (n : ℕ) (F : BinaryReading I) :
    (⊤ : Algebra I) ≤ namedMarkedCircleIIDReading n F ∈ᴮ markedCircleIIDCarrier I n :=
  circleTupleName_mem _ _ _ (fun i => namedMarkedCircleInput_mem _ (measurable_iid_reading n F i))

private theorem namedMarkedCircleIIDReading_congr {I : Type} (n : ℕ) (F H : BinaryReading I) :
    (binaryReadingName F =ᴮ binaryReadingName H) ≤ namedMarkedCircleIIDReading n F =ᴮ namedMarkedCircleIIDReading n H := by
  let Γ := (binaryReadingName F =ᴮ binaryReadingName H)
  obtain ⟨A,hA,hEvent⟩ := Γ.property
  have he : (ofSet A hA : Algebra I) = Γ := Subtype.ext hEvent
  have hRead := readings_agree_on (binaryReadingName F) (binaryReadingName H)
    (measurableBinaryName_reads F.val F.property) (measurableBinaryName_reads H.val H.property) hA he.le
  change Γ ≤ _
  rw [← he]
  apply circleTupleName_congr
  intro i
  exact namedMarkedCircleInput_eq_of_ae_on _ _ _ _ hA
    (hRead.mono (fun _ hω hIn => congrArg (fun z => fairIIDInput n z i) (hω hIn)))

/-- Actual internal graph of the IID sampler. -/
def markedCircleIIDDecodeGraph (I : Type) (n : ℕ) : Name I :=
  binaryReadingDecodeGraph (namedMarkedCircleIIDReading (I := I) n)

theorem markedCircleIIDDecodeGraph_is_function (I : Type) (n : ℕ) :
    (⊤ : Algebra I) ≤ bSet.is_function (binaryCarrier I) (markedCircleIIDCarrier I n) (markedCircleIIDDecodeGraph I n) :=
  binaryReadingDecodeGraph_is_function _ _ (namedMarkedCircleIIDReading_mem n) (namedMarkedCircleIIDReading_congr n)

theorem markedCircleIIDPreimage_mem_reading {I : Type} (n : ℕ) (T : Name I) (F : BinaryReading I) :
    (binaryReadingName F ∈ᴮ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) T) =
      (namedMarkedCircleIIDReading n F ∈ᴮ T) :=
  binaryDecoderPreimage_mem_of_output T (measuredBinaryPoint_mem_carrier F.val F.property)
    (binaryReadingDecodeGraph_mem _ F)
    ((markedCircleIIDDecodeGraph_is_function I n).trans (inf_le_left.trans inf_le_left))

/-- Completed measurable subsets of the IID training carrier. -/
def markedCircleIIDCompletedFamily (I : Type) (n : ℕ) : Name I :=
  binaryPushforwardCompletedFamily (markedCircleIIDCarrier I n) (markedCircleIIDDecodeGraph I n)

/-- The actual completed training probability of the paper's IID input law. -/
def markedCircleIIDProbabilityGraph (I : Type) (n : ℕ) : Name I :=
  binaryPushforwardCompletedProbabilityGraph (markedCircleIIDCarrier I n) (markedCircleIIDDecodeGraph I n)

/-- Training null events have binary stochastic codes on pullback. -/
def markedCircleIIDNullFamily (I : Type) (n : ℕ) : Name I :=
  binaryPushforwardNullFamily (markedCircleIIDCarrier I n) (markedCircleIIDDecodeGraph I n)

theorem markedCircleIIDNullFamily_mem {I : Type} (n : ℕ) (T : Name I) :
    (T ∈ᴮ markedCircleIIDNullFamily I n) = (T ⊆ᴮ markedCircleIIDCarrier I n) ⊓
      randomCodedNull (binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) T) :=
  binaryPushforwardNullFamily_mem _ _ _

theorem markedCircleIIDProbabilityGraph_is_function (I : Type) (n : ℕ) :
    (⊤ : Algebra I) ≤ bSet.is_function (markedCircleIIDCompletedFamily I n) (dedekindCutSpace I)
      (markedCircleIIDProbabilityGraph I n) :=
  binaryPushforwardCompletedProbabilityGraph_is_function _ _

#print axioms fairIIDInput_measurePreserving
#print axioms markedCircleIIDDecodeGraph_is_function
#print axioms markedCircleIIDPreimage_mem_reading
#print axioms markedCircleIIDNullFamily_mem
#print axioms markedCircleIIDProbabilityGraph_is_function

end A4MarkedCircle
