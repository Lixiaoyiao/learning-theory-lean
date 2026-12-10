import LeanPapers.LowRankCuts.IndexedPackedSpectralStreaming
import LeanPapers.LowRankCuts.SerialBinaryArithmeticScratch

/-! Run the serial fraction comparator inside the actual retained-column
sort and account for its shared workspace alongside matrix and index data. -/

namespace LeanPapers.LowRankCuts

def serialColumnCompare {m w : ℕ} (B : BinaryMatrix m m w) (i j : Fin m) : SerialArithmeticWork Bool :=
  let out := serialFractionLt (B i i) (B j j)
  ⟨⟨!out.arithmetic.value,out.arithmetic.gates+1⟩,out.peakBits+1⟩

theorem serialColumnCompare_spec {m w : ℕ} (B : BinaryMatrix m m w) (i j : Fin m) :
    let old := binaryFractionLt (B i i) (B j j)
    let out := serialColumnCompare B i j
    out.arithmetic = ⟨!old.value,old.gates+1⟩ ∧ out.peakBits ≤ serialFractionComparisonPeakBits w+1 := by
  obtain ⟨hv,hp⟩ := serialFractionLt_spec (B i i) (B j j)
  exact ⟨by simp only [serialColumnCompare,hv],Nat.add_le_add_right hp _⟩

/-- The existing stable merge schedules these serial comparators
sequentially, reusing one scratch reservation for their calls. -/
def serialBinaryColumnOrder {m w : ℕ} (B : BinaryMatrix m m w) : BinaryColumnSortStorage m :=
  let encoded := (List.finRange m).map encodeSortColumn
  let out := mergeSortWithIndexStorage
    (fun a b => (serialColumnCompare B (decodeSortColumn a) (decodeSortColumn b)).arithmetic.value) encoded
  let W := unsignedBits m
  ⟨⟨out.result.value.map decodeSortColumn,out.result.steps*(binaryComparisonGateBound w+1)⟩,
    (out.indexReads+m)*W,(m+out.indexWrites+m)*W,(out.peakIndexSlots+m)*W,out.peakFrames⟩

theorem serialBinaryColumnOrder_eq {m w : ℕ} (B : BinaryMatrix m m w) :
    serialBinaryColumnOrder B = binaryColumnOrderWithStorage B := by
  have hc (a b : SortColumnWord m) :
      (serialColumnCompare B (decodeSortColumn a) (decodeSortColumn b)).arithmetic.value =
        !(binaryFractionLt (B (decodeSortColumn a) (decodeSortColumn a))
            (B (decodeSortColumn b) (decodeSortColumn b))).value :=
    congrArg BinaryWork.value (serialColumnCompare_spec B (decodeSortColumn a) (decodeSortColumn b)).1
  simp only [serialBinaryColumnOrder,binaryColumnOrderWithStorage,hc]

private def serialStoredRetainedColumns {m w : ℕ} (B U : BinaryMatrix m m w) (K : ℕ) :
    StoredRetainedIndexWork m w K :=
  let order := serialBinaryColumnOrder B
  let select := serialRetainedFromOrder U K order.arithmetic.value
  let retainedOrderBits := order.arithmetic.value.length*unsignedBits m
  ⟨⟨select.arithmetic.value,order.arithmetic.gates⟩,
    order.indexReadBits+select.readBits,order.indexWrittenBits+select.writtenBits,
    max order.peakIndexBits (retainedOrderBits+select.peakRegisterBits),order.peakFrames⟩

private theorem serialStoredRetainedColumns_eq {m w : ℕ} (B U : BinaryMatrix m m w) (K : ℕ) :
    serialStoredRetainedColumns B U K = storedRetainedColumnsFromJacobi B U K := by
  simp only [serialStoredRetainedColumns,storedRetainedColumnsFromJacobi,serialBinaryColumnOrder_eq]

structure JacobiComparisonPhase (m w K : ℕ) where
  retention : JacobiRetainedIndexStorageWork m w K
  comparisonScratchBits : ℕ

/-- Materialize the staged diagonal and run its actual sort with the serial
fraction comparator. Reserve arithmetic scratch only on the sorting branch. -/
def packedRetainedColumnsWithComparisonStorage {m w : ℕ} (A : BinaryMatrix m m w) (K : ℕ) :
    JacobiComparisonPhase m w K :=
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64*(m:ℚ)/τ)
  let rounds := m^2*dyadicCount (4/τ^2)
  if h : m ≤ K then
    ⟨⟨⟨some (fun i j => binaryIdentity m w i (finCongr (min_eq_left h) j)),0⟩,0,0,0,0,0,0,0⟩,0⟩
  else
    let run := packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds
    match run.arithmetic.value with
    | none => ⟨⟨⟨none,run.arithmetic.gates⟩,run.readBits,run.writtenBits,run.peakRegisterBits,0,0,0,0⟩,0⟩
    | some (B,U) =>
      let diagonal := stagedPackedDiagonal B
      let diag : BinaryMatrix m m w := fun i _ => diagonal.value i
      let cols : BinaryMatrix m m w := fun i j => (readPackedBinaryMatrix U i j).value
      let select := serialStoredRetainedColumns diag cols K
      let diagonalBits := m*registerCellWidth w
      ⟨⟨⟨some select.arithmetic.value,run.arithmetic.gates+select.arithmetic.gates⟩,
        run.readBits+diagonal.scanned,run.writtenBits+diagonalBits,
        max run.peakRegisterBits (B.bits.length+U.bits.length+diagonalBits),
        select.indexReadBits,select.indexWrittenBits,select.peakIndexBits,select.peakSortFrames⟩,
        serialFractionComparisonPeakBits w+1⟩

theorem packedRetainedColumnsWithComparisonStorage_eq {m w : ℕ} (A : BinaryMatrix m m w) (K : ℕ) :
    (packedRetainedColumnsWithComparisonStorage A K).retention = packedRetainedColumnsWithIndexStorage A K ∧
      (packedRetainedColumnsWithComparisonStorage A K).comparisonScratchBits ≤ serialFractionComparisonPeakBits w+1 := by
  unfold packedRetainedColumnsWithComparisonStorage packedRetainedColumnsWithIndexStorage
  split
  · exact ⟨rfl,Nat.zero_le _⟩
  · dsimp only
    cases hRun : (packedJacobiProfiledRun A (BinaryFraction.encodeRat w (jacobiSweepTolerance K))
      (dyadicCount (64*(m:ℚ)/jacobiSweepTolerance K))
      (m^2*dyadicCount (4/(jacobiSweepTolerance K)^2))).arithmetic.value with
    | none => exact ⟨rfl,Nat.zero_le _⟩
    | some pair =>
      rcases pair with ⟨B,U⟩
      simp only [serialStoredRetainedColumns_eq,le_refl,and_self]

def jacobiRetentionPhasePeak (m w K : ℕ) : ℕ :=
  let M := matrixTapePayload m m w
  let D := m*registerCellWidth w
  let W := unsignedBits m
  let k := min m K
  max (packedJacobiRunPeak m w) (2*M+D) + max ((8*m^2+m)*W) (2*m*W+k*(W+1)) +
    (serialFractionComparisonPeakBits w+1)

theorem packedRetainedColumnsWithComparisonStorage_peak {m w : ℕ} (A : BinaryMatrix m m w) (K : ℕ) :
    let out := packedRetainedColumnsWithComparisonStorage A K
    out.retention.peakMatrixAndRegisterBits+out.retention.peakIndexBits+out.comparisonScratchBits ≤
      jacobiRetentionPhasePeak m w K := by
  obtain ⟨he,hcmp⟩ := packedRetainedColumnsWithComparisonStorage_eq A K
  obtain ⟨_,_,_,hmat,_,_,hind,_⟩ := packedRetainedColumnsWithIndexStorage_spec A K
  dsimp only
  rw [he]
  exact Nat.add_le_add (Nat.add_le_add hmat hind) hcmp

structure IndexedSpectralStepPhase (A : Type*) where
  arithmetic : BinaryWork A
  retentionPhaseBits : ℕ

/-- The actual covariance prefix step with its retained-column phase
running the serial comparator. The bound concerns that phase's buffers. -/
def indexedPackedSpectralPrefixStepWithComparison {n j d w m b : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j+1) m b) (K : ℕ) :
    IndexedSpectralStepPhase (Option (BinaryMatrix (2*d) (min (2*d) K) w)) :=
  let cov := packedStageCovariance order hj g archive pool
  let rot := packedRetainedColumnsWithComparisonStorage cov.value K
  let ret := rot.retention
  ⟨⟨ret.arithmetic.value,cov.gates+ret.arithmetic.gates+ret.matrixReadBits+ret.matrixWrittenBits+
    ret.indexReadBits+ret.indexWrittenBits⟩,
    ret.peakMatrixAndRegisterBits+ret.peakIndexBits+rot.comparisonScratchBits⟩

theorem indexedPackedSpectralPrefixStepWithComparison_spec {n j d w m b : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j+1) m b) (K : ℕ) :
    let out := indexedPackedSpectralPrefixStepWithComparison order hj g archive pool K
    out.arithmetic = indexedPackedSpectralPrefixStepOn order hj g archive pool K ∧
      out.retentionPhaseBits ≤ jacobiRetentionPhasePeak (2*d) w K := by
  let cov := packedStageCovariance order hj g archive pool
  have he := (packedRetainedColumnsWithComparisonStorage_eq
    (packedStageCovariance order hj g archive pool).value K).1
  exact ⟨by simp only [indexedPackedSpectralPrefixStepWithComparison,indexedPackedSpectralPrefixStepOn,
      he],
    packedRetainedColumnsWithComparisonStorage_peak cov.value K⟩

def indexedPrefixRetentionPeak (K w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => max (indexedPrefixRetentionPeak K w j) (jacobiRetentionPhasePeak (2*retainedDimension K j) w K)

/-- Run a whole sampled prefix with the serial comparison retention phase,
reusing its workspace from one cut to the next. -/
def binarySampledPrefixWithComparisonWorkspace {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) : (j : ℕ) → j ≤ n → PrefixTape n m b j →
      IndexedSpectralStepPhase (Option (BinaryPrefixArchive w j (retainedDimension K j)))
  | 0, _, _ => ⟨⟨some .start,0⟩,0⟩
  | j+1,hj,z =>
    let prev := binarySampledPrefixWithComparisonWorkspace order g j (by omega) z.1
    match prev.arithmetic.value with
    | none => ⟨⟨none,prev.arithmetic.gates⟩,prev.retentionPhaseBits⟩
    | some a =>
      let next := indexedPackedSpectralPrefixStepWithComparison order hj g a z.2 K
      ⟨⟨next.arithmetic.value.map (a.extend ·),prev.arithmetic.gates+next.arithmetic.gates⟩,
        max prev.retentionPhaseBits next.retentionPhaseBits⟩

theorem binarySampledPrefixWithComparisonWorkspace_spec {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    let out := binarySampledPrefixWithComparisonWorkspace (K := K) order g j hj z
    out.arithmetic = binarySampledPrefixWithIndexedRetention (K := K) order g j hj z ∧
      out.retentionPhaseBits ≤ indexedPrefixRetentionPeak K w j := by
  induction j with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ j ih =>
    have hj₀ : j ≤ n := by omega
    have hj₁ : j < n := by omega
    obtain ⟨hv,hp⟩ := ih hj₀ z.1
    cases ha : (binarySampledPrefixWithIndexedRetention (K := K) order g j hj₀ z.1).value with
    | none =>
      simp only [binarySampledPrefixWithComparisonWorkspace,binarySampledPrefixWithIndexedRetention,hv,ha,true_and]
      exact hp.trans (le_max_left _ _)
    | some a =>
      obtain ⟨hs,hsp⟩ := indexedPackedSpectralPrefixStepWithComparison_spec order hj₁ g a z.2 K
      simp only [binarySampledPrefixWithComparisonWorkspace,binarySampledPrefixWithIndexedRetention,hv,ha,hs,true_and]
      exact max_le_max hp hsp

end LeanPapers.LowRankCuts
