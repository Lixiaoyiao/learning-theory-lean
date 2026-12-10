import A4NamedDecoderImageSections
import A4NamedCircleTupleReadings
import A4NamedCircleProbabilityIID
import A4CHNamedIidMeasureGraph

/-! Exact mixed-name readings of the actual nested IID input tuples. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

open private namedCircleReading_bands from A4NamedCircleSections

instance markedCircleTuple_measurableEq (r : ℕ) : MeasurableEq (Fin r → Input) where
  measurableSet_diagonal := by
    have he : diagonal (Fin r → Input) =
        ⋂ i : Fin r, {p : (Fin r → Input) × (Fin r → Input) | p.1 i = p.2 i} := by
      ext p
      simp only [mem_diagonal_iff,mem_iInter,mem_setOf_eq,funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)

def namedMarkedCircleTuplePoint {I : Type} (r : ℕ) (f : MeasureReading I (Fin r → Input)) : Name I :=
  circleTupleName r (fun i => namedCircleDatum (fun ω => f.val ω i)
    ((measurable_pi_apply i).comp f.property))

theorem namedMarkedCircleTuplePoint_typed {I : Type} (r : ℕ) (f : MeasureReading I (Fin r → Input)) :
    (⊤ : B I) ≤ namedMarkedCircleTuplePoint r f ∈ᴮ markedCircleIIDCarrier I r :=
  circleTupleName_mem _ _ _ (fun i => namedCircleDatum_mem _ ((measurable_pi_apply i).comp f.property))

theorem namedMarkedCircleTuplePoint_equality {I : Type} (r : ℕ)
    (f g : MeasureReading I (Fin r → Input)) :
    (namedMarkedCircleTuplePoint r f =ᴮ namedMarkedCircleTuplePoint r g) =
      (ofSet {ω | f.val ω = g.val ω} (measurableSet_eq_fun f.property g.property) : B I) := by
  rw [namedMarkedCircleTuplePoint,namedMarkedCircleTuplePoint,circleTupleName_equality]
  let E (i : Fin r) : Set (Sample I) := {ω | f.val ω i = g.val ω i}
  have hE (i : Fin r) : MeasurableSet (E i) :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp f.property) ((measurable_pi_apply i).comp g.property)
  have hEq (i : Fin r) : (namedCircleDatum (fun ω => f.val ω i) ((measurable_pi_apply i).comp f.property) =ᴮ
      namedCircleDatum (fun ω => g.val ω i) ((measurable_pi_apply i).comp g.property)) = ofSet (E i) (hE i) :=
    namedCircleDatum_equality _ _ _ _
  simp only [hEq]
  rw [← ofSet_iInter E hE]
  apply ofSet_congr
  ext ω
  simp only [mem_iInter,E,mem_setOf_eq,funext_iff]

private def consReading {I : Type} {r : ℕ} (f : MeasureReading I Input) (g : MeasureReading I (Fin r → Input)) :
    MeasureReading I (Fin (r+1) → Input) :=
  ⟨fun ω => Fin.cons (f.val ω) (g.val ω), measurable_pi_iff.mpr (fun i =>
    Fin.cases f.property (fun j => (measurable_pi_apply j).comp g.property) i)⟩

private theorem namedMarkedCircleTuplePoint_cons {I : Type} {r : ℕ}
    (f : MeasureReading I Input) (g : MeasureReading I (Fin r → Input)) :
    namedMarkedCircleTuplePoint (r+1) (consReading f g) =
      bSet.pair (namedCircleDatum f.val f.property) (namedMarkedCircleTuplePoint r g) := by
  unfold namedMarkedCircleTuplePoint consReading
  rfl

set_option maxHeartbeats 1150000 in
theorem namedMarkedCircleTuplePoint_cover {I : Type} {Γ : B I} (r : ℕ) (z : Name I)
    (hz : Γ ≤ z ∈ᴮ markedCircleIIDCarrier I r) :
    Γ ≤ ⨆ f : MeasureReading I (Fin r → Input), z =ᴮ namedMarkedCircleTuplePoint r f := by
  induction r generalizing z with
  | zero =>
    let f : MeasureReading I (Fin 0 → Input) := ⟨fun _ => Fin.elim0,measurable_const⟩
    exact le_iSup_of_le f (bSet.eq_mem_singleton hz)
  | succ r ih =>
    obtain ⟨a,ha,b,hb,he⟩ := bSet.mem_prod_iff₂.mp (show Γ ≤ z ∈ᴮ
      bSet.prod (markedCircleInputCarrier I) (markedCircleIIDCarrier I r) from hz)
    have hA := namedCircleReading_bands (show Γ ≤ a ∈ᴮ circleTaggedCarrier I 3 from ha)
    have hB := ih b hb
    refine (le_inf he (le_inf hA hB)).trans ?_
    rw [iSup_inf_iSup,inf_iSup_eq']
    apply iSup_le
    rintro ⟨u,v⟩
    apply le_iSup_of_le (consReading u v)
    rw [namedMarkedCircleTuplePoint_cons]
    exact bSet.bv_trans inf_le_left (bSet.pair_congr (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))

/-- The full named presentation of native finite input tuples. -/
def markedCircleIIDNativePoints (I : Type) (r : ℕ) : NamedNativePoints I (Fin r → Input) where
  carrier := markedCircleIIDCarrier I r
  point := namedMarkedCircleTuplePoint r
  typed := namedMarkedCircleTuplePoint_typed r
  point_eq := namedMarkedCircleTuplePoint_equality r
  cover := fun z => namedMarkedCircleTuplePoint_cover r z le_rfl

set_option maxHeartbeats 800000 in
theorem markedCircleIIDDecodeGraph_point {I : Type} (r : ℕ) (g : BinaryReading I) :
    (⊤ : B I) ≤ bSet.pair (binaryReadingName g)
      ((markedCircleIIDNativePoints I r).point
        ⟨fairIIDInput r ∘ g.val,(fairIIDInput_measurePreserving r).measurable.comp g.property⟩)
      ∈ᴮ markedCircleIIDDecodeGraph I r := by
  change (⊤ : B I) ≤ bSet.pair (binaryReadingName g) (namedMarkedCircleIIDReading r g) ∈ᴮ
    markedCircleIIDDecodeGraph I r
  exact binaryReadingDecodeGraph_mem (namedMarkedCircleIIDReading r) g

#print axioms markedCircleIIDNativePoints
#print axioms markedCircleIIDDecodeGraph_point

end A4MarkedCircle

