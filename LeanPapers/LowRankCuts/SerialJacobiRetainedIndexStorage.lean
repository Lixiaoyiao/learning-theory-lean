import LeanPapers.LowRankCuts.BinaryColumnOrderStorage
import LeanPapers.LowRankCuts.SerialPackedJacobiRetention

/-! Retained-column extraction using the packed Jacobi run, a staged
diagonal, fixed-width sort indices and the certified serial index selector. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def stagedPackedDiagonal {m w : ℕ} (B : PackedBinaryMatrix m m w) :
    SerialAccess (Fin m → BinaryFraction w) :=
  let entries := Vector.ofFn fun i => readPackedBinaryMatrix B i i
  ⟨fun i => (entries.get i).value,∑ i, (entries.get i).scanned⟩

private theorem stagedPackedDiagonal_spec {m w : ℕ} (B : BinaryMatrix m m w) :
    let out := stagedPackedDiagonal (packBinaryMatrix B)
    (∀ i, out.value i = B i i) ∧ out.scanned ≤ m*matrixTapePayload m m w := by
  have h (i : Fin m) :
      (Vector.ofFn (fun j : Fin m => readPackedBinaryMatrix (packBinaryMatrix B) j j)).get i =
        readPackedBinaryMatrix (packBinaryMatrix B) i i := Vector.getElem_ofFn i.isLt
  simp only [stagedPackedDiagonal,h]
  refine ⟨fun i => (readPackedBinaryMatrix_spec B i i).1,?_⟩
  calc
    _ ≤ ∑ _i : Fin m, matrixTapePayload m m w :=
      Finset.sum_le_sum (fun i _ => (readPackedBinaryMatrix_spec B i i).2)
    _ = _ := by simp

structure JacobiRetainedIndexStorageWork (m w K : ℕ) where
  arithmetic : BinaryWork (Option (BinaryMatrix m (min m K) w))
  matrixReadBits : ℕ
  matrixWrittenBits : ℕ
  peakMatrixAndRegisterBits : ℕ
  indexReadBits : ℕ
  indexWrittenBits : ℕ
  peakIndexBits : ℕ
  peakSortFrames : ℕ

/-- Materialize the diagonal once and retain the packed rotation matrix for
coefficient reads. This measures preparation. Later accesses to the
returned coefficient function use the packed matrix accessor. -/
def packedRetainedColumnsWithIndexStorage {m w : ℕ} (A : BinaryMatrix m m w) (K : ℕ) :
    JacobiRetainedIndexStorageWork m w K :=
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64*(m:ℚ)/τ)
  let rounds := m^2*dyadicCount (4/τ^2)
  if h : m ≤ K then
    ⟨⟨some (fun i j => binaryIdentity m w i (finCongr (min_eq_left h) j)),0⟩,0,0,0,0,0,0,0⟩
  else
    let run := packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds
    match run.arithmetic.value with
    | none => ⟨⟨none,run.arithmetic.gates⟩,run.readBits,run.writtenBits,run.peakRegisterBits,0,0,0,0⟩
    | some (B,U) =>
      let diagonal := stagedPackedDiagonal B
      let diag : BinaryMatrix m m w := fun i _ => diagonal.value i
      let cols : BinaryMatrix m m w := fun i j => (readPackedBinaryMatrix U i j).value
      let select := storedRetainedColumnsFromJacobi diag cols K
      let diagonalBits := m*registerCellWidth w
      ⟨⟨some select.arithmetic.value,run.arithmetic.gates+select.arithmetic.gates⟩,
        run.readBits+diagonal.scanned,run.writtenBits+diagonalBits,
        max run.peakRegisterBits (B.bits.length+U.bits.length+diagonalBits),
        select.indexReadBits,select.indexWrittenBits,select.peakIndexBits,select.peakSortFrames⟩

private theorem binaryColumnOrder_eq_of_diagonal {m w : ℕ} (B C : BinaryMatrix m m w)
    (h : ∀ i, B i i = C i i) : binaryColumnOrder B = binaryColumnOrder C := by
  have cmp : (fun i j => !(binaryFractionLt (B i i) (B j j)).value) =
      fun i j => !(binaryFractionLt (C i i) (C j j)).value := by
    funext i j
    rw [h,h]
  simp only [binaryColumnOrder,cmp]

theorem packedRetainedColumnsWithIndexStorage_spec {m w : ℕ} (A : BinaryMatrix m m w) (K : ℕ) :
    let τ := jacobiSweepTolerance K
    let rounds := m^2*dyadicCount (4/τ^2)
    let out := packedRetainedColumnsWithIndexStorage A K
    let M := matrixTapePayload m m w
    let D := m*registerCellWidth w
    let W := unsignedBits m
    let k := min m K
    out.arithmetic = binaryRetainedColumnsOn A K ∧
      out.matrixReadBits ≤ rounds*packedJacobiRunReadStep m w+m*M ∧
      out.matrixWrittenBits ≤ 2*M+rounds*packedJacobiRunWriteStep m w+D ∧
      out.peakMatrixAndRegisterBits ≤ max (packedJacobiRunPeak m w) (2*M+D) ∧
      out.indexReadBits ≤ (8*m^2+m)*W+k*(m*W) ∧
      out.indexWrittenBits ≤ (8*m^2+2*m)*W+(m*W+k*(W+1)) ∧
      out.peakIndexBits ≤ max ((8*m^2+m)*W) (2*m*W+k*(W+1)) ∧
      out.peakSortFrames ≤ 2*m+1 := by
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64*(m:ℚ)/τ)
  let rounds := m^2*dyadicCount (4/τ^2)
  let binaryτ := BinaryFraction.encodeRat w τ
  by_cases h : m ≤ K
  · simp [packedRetainedColumnsWithIndexStorage,binaryRetainedColumnsOn,h]
  · obtain ⟨hV,hG,hR,hW,hP⟩ := packedJacobiProfiledRun_spec A binaryτ depth rounds
    cases hOut : (binaryJacobiRun A binaryτ depth rounds).value with
    | none =>
      have hMap : (packedJacobiProfiledRun A binaryτ depth rounds).arithmetic.value = none := by
        rw [hV,hOut,Option.map_none]
      dsimp only [packedRetainedColumnsWithIndexStorage,binaryRetainedColumnsOn]
      simp only [dif_neg h]
      rw [show (packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds).arithmetic.value = none from hMap,
        show (binaryJacobiRun A (BinaryFraction.encodeRat w τ) depth rounds).value = none from hOut]
      refine ⟨?_,hR.trans (Nat.le_add_right _ _),hW.trans (Nat.le_add_right _ _),
        hP.trans (le_max_left _ _),Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
      rw [show (packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds).arithmetic.gates = _ from hG]
    | some pair =>
      obtain ⟨B,U⟩ := pair
      have hMap : (packedJacobiProfiledRun A binaryτ depth rounds).arithmetic.value =
          some (packBinaryMatrix B,packBinaryMatrix U) := by rw [hV,hOut,Option.map_some]
      let d := stagedPackedDiagonal (packBinaryMatrix B)
      let diag : BinaryMatrix m m w := fun i _ => d.value i
      let cols : BinaryMatrix m m w := fun i j => (readPackedBinaryMatrix (packBinaryMatrix U) i j).value
      have hCols : cols = U := by
        funext i j
        exact (readPackedBinaryMatrix_spec U i j).1
      obtain ⟨hD,hDR⟩ := stagedPackedDiagonal_spec B
      have hSort : binaryColumnOrder diag = binaryColumnOrder B :=
        binaryColumnOrder_eq_of_diagonal diag B hD
      obtain ⟨hSelect,hSR,hSW,hSP,hSF⟩ := storedRetainedColumnsFromJacobi_spec diag cols K
      obtain ⟨hSelected,hSG,_,_,_⟩ := serialOrderedRetainedColumns_spec diag cols K
      rw [hSort,hCols] at hSelected
      rw [hSort,hCols] at hSG
      dsimp only [packedRetainedColumnsWithIndexStorage,binaryRetainedColumnsOn]
      simp only [dif_neg h]
      rw [show (packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds).arithmetic.value = _ from hMap,
        show (binaryJacobiRun A (BinaryFraction.encodeRat w τ) depth rounds).value = _ from hOut]
      refine ⟨?_,Nat.add_le_add hR hDR,Nat.add_le_add_right hW _,max_le_max hP ?_,hSR,hSW,hSP,hSF⟩
      · change BinaryWork.mk (some (storedRetainedColumnsFromJacobi diag cols K).arithmetic.value)
          ((packedJacobiProfiledRun A binaryτ depth rounds).arithmetic.gates+
            (storedRetainedColumnsFromJacobi diag cols K).arithmetic.gates) = _
        rw [hSelect,hCols,hSelected,hSG,hG]
      · rw [packBinaryMatrix_length,packBinaryMatrix_length]
        omega

end LeanPapers.LowRankCuts
