import LeanPapers.LowRankCuts.SerialJacobiProfiledRun
import LeanPapers.LowRankCuts.SerialPackedMatrix

/-! The Jacobi products retain their outer input, intermediate and output
matrices as packed tapes. The numeric update is the same as the original. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

/-- Read and write bounds include the pivot pass, selected-coefficient
lookups, energy registers, and all three serial packed products. -/
def packedJacobiProfiledUpdate {m w : ℕ} (A U : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    SerialKernelWork (Option (PackedBinaryMatrix m m w × PackedBinaryMatrix m m w)) :=
  let stop := serialJacobiStopRegisters A τ
  let turn := serialJacobiPivotRoundWithStop A depth stop.arithmetic
  let controlReads := turn.matrixReadBits+stop.readBits
  let controlWrites := turn.matrixWrittenBits+stop.writtenBits
  let controlPeak := turn.peakMatrixPayload+stop.peakRegisterBits
  match turn.arithmetic.value with
  | none => ⟨⟨none,turn.arithmetic.gates⟩,controlReads,controlWrites,controlPeak⟩
  | some Q =>
    let a := packBinaryMatrix A
    let u := packBinaryMatrix U
    let q := packBinaryMatrix Q
    let qt := packBinaryMatrix Qᵀ
    let inputWrites := a.bits.length+u.bits.length+q.bits.length+qt.bits.length
    let left := packedMatrixMultiply qt a
    let conjugate := packedMatrixMultiply left.arithmetic.value q
    let accumulated := packedMatrixMultiply u q
    let held := inputWrites+left.arithmetic.value.bits.length+
      conjugate.arithmetic.value.bits.length+accumulated.arithmetic.value.bits.length
    let workPeak := max left.peakRegisterBits (max conjugate.peakRegisterBits accumulated.peakRegisterBits)
    ⟨⟨some (conjugate.arithmetic.value,accumulated.arithmetic.value),
      turn.arithmetic.gates+left.arithmetic.gates+conjugate.arithmetic.gates+accumulated.arithmetic.gates⟩,
      controlReads+(left.readBits+conjugate.readBits+accumulated.readBits),
      controlWrites+inputWrites+(left.writtenBits+conjugate.writtenBits+accumulated.writtenBits),
      max controlPeak (held+workPeak)⟩

def packedJacobiUpdateReadBound (m w : ℕ) : ℕ :=
  4*matrixTapePayload m m w+serialMatrixEntryReads (m*m) w+3*(m*m*packedMatrixEntryReadBound m m m w)

def packedJacobiUpdateWriteBound (m w : ℕ) : ℕ :=
  matrixTapePayload m m w+serialMatrixEntryPayload (m*m) w+4*matrixTapePayload m m w+
    3*(m*m*(serialMatrixEntryPayload m w+registerCellWidth w))

/-- Keep a conservative allowance for all seven product matrices in
addition to the maximum of the checked per-product workspace peaks. -/
def packedJacobiUpdatePeakBound (m w : ℕ) : ℕ :=
  max (matrixTapePayload m m w+serialMatrixEntryPayload (m*m) w)
    (7*matrixTapePayload m m w+packedMatrixMultiplyPeakBound m m m w)

theorem packedJacobiProfiledUpdate_spec {m w : ℕ} (A U : BinaryMatrix m m w)
    (τ : BinaryFraction w) (depth : ℕ) :
    let out := packedJacobiProfiledUpdate A U τ depth
    let original := binaryJacobiUpdate A U τ depth
    out.arithmetic.value = original.value.map (fun (B,V) => (packBinaryMatrix B,packBinaryMatrix V)) ∧
      out.arithmetic.gates = original.gates ∧
      out.readBits ≤ packedJacobiUpdateReadBound m w ∧
      out.writtenBits ≤ packedJacobiUpdateWriteBound m w ∧
      out.peakRegisterBits ≤ packedJacobiUpdatePeakBound m w := by
  let stop := serialJacobiStopRegisters A τ
  let turn := serialJacobiPivotRoundWithStop A depth stop.arithmetic
  let M := matrixTapePayload m m w
  obtain ⟨hS,hSR,hSW,hSP⟩ := serialJacobiStopRegisters_spec A τ
  have hTurn : turn = serialJacobiPivotRound A τ depth := by
    unfold turn serialJacobiPivotRound
    rw [show stop.arithmetic = _ from hS]
  obtain ⟨hA,hMR,hMW,hMP⟩ := serialJacobiPivotRound_spec A τ depth
  have hArith : turn.arithmetic = binaryJacobiRound A τ depth := hTurn ▸ hA
  have hMR' : turn.matrixReadBits ≤ 4*M := hTurn ▸ hMR
  have hMW' : turn.matrixWrittenBits ≤ M := hTurn ▸ hMW
  have hMP' : turn.peakMatrixPayload ≤ M := hTurn ▸ hMP
  have hControlRead : turn.matrixReadBits+stop.readBits ≤ 4*M+serialMatrixEntryReads (m*m) w :=
    Nat.add_le_add hMR' hSR
  have hControlWrite : turn.matrixWrittenBits+stop.writtenBits ≤ M+serialMatrixEntryPayload (m*m) w :=
    Nat.add_le_add hMW' hSW
  have hControlPeak : turn.peakMatrixPayload+stop.peakRegisterBits ≤ M+serialMatrixEntryPayload (m*m) w :=
    Nat.add_le_add hMP' hSP
  have hShape : serialJacobiPivotRoundWithStop A depth (serialJacobiStopRegisters A τ).arithmetic = turn := rfl
  cases hQ : (binaryJacobiRound A τ depth).value with
  | none =>
    simp only [packedJacobiProfiledUpdate,hShape,hArith,hQ,binaryJacobiUpdate,Option.map_none,true_and]
    exact ⟨hControlRead.trans (Nat.le_add_right _ _),
      hControlWrite.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
      hControlPeak.trans (le_max_left _ _)⟩
  | some Q =>
    let q := packBinaryMatrix Q
    let qt := packBinaryMatrix Qᵀ
    let a := packBinaryMatrix A
    let u := packBinaryMatrix U
    let left := packedMatrixMultiply qt a
    let conjugate := packedMatrixMultiply left.arithmetic.value q
    let accumulated := packedMatrixMultiply u q
    obtain ⟨hl,hlg,hLR,hLW,hLP⟩ := packedMatrixMultiply_spec Qᵀ A
    have hl' : left.arithmetic.value = packBinaryMatrix (binaryMatrixMultiply Qᵀ A).value := hl
    have hc := packedMatrixMultiply_spec (binaryMatrixMultiply Qᵀ A).value Q
    have hcv : conjugate.arithmetic.value =
        packBinaryMatrix (binaryMatrixMultiply (binaryMatrixMultiply Qᵀ A).value Q).value := by
      unfold conjugate
      rw [hl']
      exact hc.1
    have hcg : conjugate.arithmetic.gates =
        (binaryMatrixMultiply (binaryMatrixMultiply Qᵀ A).value Q).gates := by
      unfold conjugate
      rw [hl']
      exact hc.2.1
    have hCR : conjugate.readBits ≤ m*m*packedMatrixEntryReadBound m m m w := by
      unfold conjugate
      rw [hl']
      exact hc.2.2.1
    have hCW : conjugate.writtenBits ≤ m*m*(serialMatrixEntryPayload m w+registerCellWidth w) := by
      unfold conjugate
      rw [hl']
      exact hc.2.2.2.1
    have hCP : conjugate.peakRegisterBits ≤ packedMatrixMultiplyPeakBound m m m w := by
      unfold conjugate
      rw [hl']
      exact hc.2.2.2.2
    obtain ⟨ha,hag,hAR,hAW,hAP⟩ := packedMatrixMultiply_spec U Q
    have ha' : accumulated.arithmetic.value = packBinaryMatrix (binaryMatrixMultiply U Q).value := ha
    simp only [packedJacobiProfiledUpdate,hShape,hArith,hQ,binaryJacobiUpdate,Option.map_some]
    refine ⟨?_,?_,?_,?_,?_⟩
    · change some (conjugate.arithmetic.value,accumulated.arithmetic.value) = _
      rw [hcv,ha']
    · change (binaryJacobiRound A τ depth).gates+left.arithmetic.gates+conjugate.arithmetic.gates+
        accumulated.arithmetic.gates = _
      rw [show left.arithmetic.gates = _ from hlg,hcg,show accumulated.arithmetic.gates = _ from hag]
    · exact Nat.add_le_add hControlRead
        ((Nat.add_le_add (Nat.add_le_add hLR hCR) hAR).trans_eq (by ring))
    · change (turn.matrixWrittenBits+stop.writtenBits)+(a.bits.length+u.bits.length+q.bits.length+qt.bits.length)+
        (left.writtenBits+conjugate.writtenBits+accumulated.writtenBits) ≤ _
      have hLen : a.bits.length+u.bits.length+q.bits.length+qt.bits.length = 4*M := by
        simp only [a,u,q,qt,packBinaryMatrix_length,M]
        ring
      rw [hLen]
      exact Nat.add_le_add (Nat.add_le_add_right hControlWrite _)
        ((Nat.add_le_add (Nat.add_le_add hLW hCW) hAW).trans_eq (by ring))
    · change max (turn.peakMatrixPayload+stop.peakRegisterBits)
        ((a.bits.length+u.bits.length+q.bits.length+qt.bits.length+
          left.arithmetic.value.bits.length+conjugate.arithmetic.value.bits.length+accumulated.arithmetic.value.bits.length)+
          max left.peakRegisterBits (max conjugate.peakRegisterBits accumulated.peakRegisterBits)) ≤ _
      have hLen : a.bits.length+u.bits.length+q.bits.length+qt.bits.length+
          left.arithmetic.value.bits.length+conjugate.arithmetic.value.bits.length+accumulated.arithmetic.value.bits.length =
          7*M := by
        rw [hl',hcv,ha']
        simp only [a,u,q,qt,packBinaryMatrix_length,M]
        ring
      rw [hLen]
      exact max_le (hControlPeak.trans (le_max_left _ _))
        ((Nat.add_le_add_left (max_le hLP (max_le hCP hAP)) _).trans (le_max_right _ _))

end LeanPapers.LowRankCuts
