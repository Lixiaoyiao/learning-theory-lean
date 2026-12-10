import A4NamedCircleIIDNativePoints
import A4NamedCircleProductProbability

/-! Native readings of the actual grouped training records, with exact
Boolean equality and every mixed name covered by those readings. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

open private productReading_measurable from A4NamedCircleProductProbability

instance markedCircleGroupedTuple_measurableEq (r n : ℕ) : MeasurableEq (Fin r → Fin n → Input) where
  measurableSet_diagonal := by
    have he : diagonal (Fin r → Fin n → Input) =
        ⋂ i : Fin r, {p : (Fin r → Fin n → Input) × (Fin r → Fin n → Input) | p.1 i = p.2 i} := by
      ext p
      simp only [mem_diagonal_iff,mem_iInter,mem_setOf_eq,funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)

def namedMarkedCircleGroupedPoint {I : Type} (r n : ℕ) (f : MeasureReading I (Fin r → Fin n → Input)) : Name I :=
  circleTupleName r (fun i => namedMarkedCircleTuplePoint n ⟨fun ω => f.val ω i, (measurable_pi_apply i).comp f.property⟩)

theorem namedMarkedCircleGroupedPoint_typed {I : Type} (r n : ℕ) (f : MeasureReading I (Fin r → Fin n → Input)) :
    (⊤ : B I) ≤ namedMarkedCircleGroupedPoint r n f ∈ᴮ markedCircleProductTrainCarrier I r n :=
  circleTupleName_mem _ _ _ (fun i => namedMarkedCircleTuplePoint_typed n ⟨fun ω => f.val ω i, (measurable_pi_apply i).comp f.property⟩)

theorem namedMarkedCircleGroupedPoint_equality {I : Type} (r n : ℕ)
    (f g : MeasureReading I (Fin r → Fin n → Input)) :
    (namedMarkedCircleGroupedPoint r n f =ᴮ namedMarkedCircleGroupedPoint r n g) =
      (ofSet {ω | f.val ω = g.val ω} (measurableSet_eq_fun f.property g.property) : B I) := by
  rw [namedMarkedCircleGroupedPoint,namedMarkedCircleGroupedPoint,circleTupleName_equality]
  let E (i : Fin r) : Set (Sample I) := {ω | f.val ω i = g.val ω i}
  have hE (i : Fin r) : MeasurableSet (E i) :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp f.property) ((measurable_pi_apply i).comp g.property)
  have hEq (i : Fin r) :
      (namedMarkedCircleTuplePoint n ⟨fun ω => f.val ω i, (measurable_pi_apply i).comp f.property⟩ =ᴮ
       namedMarkedCircleTuplePoint n ⟨fun ω => g.val ω i, (measurable_pi_apply i).comp g.property⟩) =
        ofSet (E i) (hE i) := namedMarkedCircleTuplePoint_equality n _ _
  simp only [hEq]
  rw [← ofSet_iInter E hE]
  apply ofSet_congr
  ext ω
  simp only [mem_iInter,E,mem_setOf_eq,funext_iff]

private def groupedConsReading {I : Type} {r n : ℕ} (f : MeasureReading I (Fin n → Input)) (g : MeasureReading I (Fin r → Fin n → Input)) :
    MeasureReading I (Fin (r+1) → Fin n → Input) :=
  ⟨fun ω => Fin.cons (f.val ω) (g.val ω), measurable_pi_iff.mpr (fun i =>
    Fin.cases f.property (fun j => (measurable_pi_apply j).comp g.property) i)⟩

private theorem namedMarkedCircleGroupedPoint_cons {I : Type} {r n : ℕ}
    (f : MeasureReading I (Fin n → Input)) (g : MeasureReading I (Fin r → Fin n → Input)) :
    namedMarkedCircleGroupedPoint (r+1) n (groupedConsReading f g) =
      bSet.pair (namedMarkedCircleTuplePoint n f) (namedMarkedCircleGroupedPoint r n g) := by
  unfold namedMarkedCircleGroupedPoint groupedConsReading
  rfl

set_option maxHeartbeats 1150000 in
theorem namedMarkedCircleGroupedPoint_cover {I : Type} {Γ : B I} (r n : ℕ) (z : Name I)
    (hz : Γ ≤ z ∈ᴮ markedCircleProductTrainCarrier I r n) :
    Γ ≤ ⨆ f : MeasureReading I (Fin r → Fin n → Input), z =ᴮ namedMarkedCircleGroupedPoint r n f := by
  induction r generalizing z with
  | zero =>
    let f : MeasureReading I (Fin 0 → Fin n → Input) := ⟨fun _ => Fin.elim0,measurable_const⟩
    exact le_iSup_of_le f (bSet.eq_mem_singleton hz)
  | succ r ih =>
    obtain ⟨a,ha,b,hb,he⟩ := bSet.mem_prod_iff₂.mp (show Γ ≤ z ∈ᴮ
      bSet.prod (markedCircleIIDCarrier I n) (markedCircleProductTrainCarrier I r n) from hz)
    have hA := namedMarkedCircleTuplePoint_cover n a ha
    have hB := ih b hb
    refine (le_inf he (le_inf hA hB)).trans ?_
    rw [iSup_inf_iSup,inf_iSup_eq']
    apply iSup_le
    rintro ⟨u,v⟩
    apply le_iSup_of_le (groupedConsReading u v)
    rw [namedMarkedCircleGroupedPoint_cons]
    exact bSet.bv_trans inf_le_left (bSet.pair_congr (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))

/-- The full named presentation of native finite input tuples. -/
def markedCircleGroupedNativePoints (I : Type) (r n : ℕ) : NamedNativePoints I (Fin r → Fin n → Input) where
  carrier := markedCircleProductTrainCarrier I r n
  point := namedMarkedCircleGroupedPoint r n
  typed := namedMarkedCircleGroupedPoint_typed r n
  point_eq := namedMarkedCircleGroupedPoint_equality r n
  cover := fun z => namedMarkedCircleGroupedPoint_cover r n z le_rfl

set_option maxHeartbeats 950000 in
theorem markedCircleGroupedDecodeGraph_point {I : Type} (r n : ℕ) (g : BinaryReading I) :
    (⊤ : B I) ≤ bSet.pair (binaryReadingName g)
      ((markedCircleGroupedNativePoints I r n).point
        ⟨fairMarkedCircleProductTrain r n ∘ g.val,
          (fairMarkedCircleProductTrain_measurePreserving r n).measurable.comp g.property⟩)
      ∈ᴮ markedCircleProductTrainDecodeGraph I r n := by
  change (⊤ : B I) ≤ bSet.pair (binaryReadingName g) (namedMarkedCircleProductTrainReading r n g) ∈ᴮ
    markedCircleProductTrainDecodeGraph I r n
  exact binaryReadingDecodeGraph_mem (namedMarkedCircleProductTrainReading r n) g

#print axioms markedCircleGroupedNativePoints
#print axioms markedCircleGroupedDecodeGraph_point

end A4MarkedCircle

