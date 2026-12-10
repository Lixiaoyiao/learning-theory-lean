import LeanPapers.LowRankCuts.SerialJacobiPivotRound
import LeanPapers.LowRankCuts.SerialJacobiStopRegisters

/-! One Jacobi update with checked outer matrix traffic in pivot control,
and checked register-tape traffic in the energy test and products. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

structure SerialJacobiProfileWork (m w : ℕ) where
  arithmetic : BinaryWork (Option (BinaryMatrix m m w × BinaryMatrix m m w))
  matrixReadBits : ℕ
  matrixWrittenBits : ℕ
  peakMatrixPayload : ℕ
  registerReadBits : ℕ
  registerWrittenBits : ℕ
  peakRegisterPayload : ℕ

/-- Execute the same update using the serial energy replay, one forward
pivot pass, three coefficient scans when a pivot is selected, and serial
register replay for its three matrix products. -/
def serialJacobiProfiledUpdate {m w : ℕ} (A U : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    SerialJacobiProfileWork m w :=
  let stop := serialJacobiStopRegisters A τ
  let turn := serialJacobiPivotRoundWithStop A depth stop.arithmetic
  match turn.arithmetic.value with
  | none => ⟨⟨none,turn.arithmetic.gates⟩,turn.matrixReadBits,turn.matrixWrittenBits,turn.peakMatrixPayload,
      stop.readBits,stop.writtenBits,stop.peakRegisterBits⟩
  | some Q =>
    let left := serialMatrixMultiply Qᵀ A
    let conjugate := serialMatrixMultiply left.arithmetic.value Q
    let accumulated := serialMatrixMultiply U Q
    ⟨⟨some (conjugate.arithmetic.value,accumulated.arithmetic.value),
      turn.arithmetic.gates+left.arithmetic.gates+conjugate.arithmetic.gates+accumulated.arithmetic.gates⟩,
      turn.matrixReadBits,turn.matrixWrittenBits,turn.peakMatrixPayload,
      stop.readBits+(left.readBits+conjugate.readBits+accumulated.readBits),
      stop.writtenBits+(left.writtenBits+conjugate.writtenBits+accumulated.writtenBits),
      max stop.peakRegisterBits (max left.peakRegisterBits (max conjugate.peakRegisterBits accumulated.peakRegisterBits))⟩

def jacobiControlMatrixPayload (m w : ℕ) : ℕ := m*m*registerCellWidth w

def jacobiCombinedRegisterReads (m w : ℕ) : ℕ :=
  serialMatrixEntryReads (m*m) w+3*(m*m*serialMatrixEntryReads m w)

def jacobiCombinedRegisterWrites (m w : ℕ) : ℕ :=
  serialMatrixEntryPayload (m*m) w+3*(m*m*serialMatrixEntryPayload m w)

def jacobiCombinedPeakRegister (m w : ℕ) : ℕ :=
  max (serialMatrixEntryPayload (m*m) w) (serialMatrixEntryPayload m w)

theorem serialJacobiProfiledUpdate_spec {m w : ℕ} (A U : BinaryMatrix m m w)
    (τ : BinaryFraction w) (depth : ℕ) :
    let out := serialJacobiProfiledUpdate A U τ depth
    let M := jacobiControlMatrixPayload m w
    out.arithmetic = binaryJacobiUpdate A U τ depth ∧
      out.matrixReadBits ≤ 4*M ∧ out.matrixWrittenBits ≤ M ∧ out.peakMatrixPayload ≤ M ∧
      out.registerReadBits ≤ jacobiCombinedRegisterReads m w ∧
      out.registerWrittenBits ≤ jacobiCombinedRegisterWrites m w ∧
      out.peakRegisterPayload ≤ jacobiCombinedPeakRegister m w := by
  let stop := serialJacobiStopRegisters A τ
  let turn := serialJacobiPivotRoundWithStop A depth stop.arithmetic
  obtain ⟨hS,hSR,hSW,hSP⟩ := serialJacobiStopRegisters_spec A τ
  have hTurn : turn = serialJacobiPivotRound A τ depth := by
    unfold turn serialJacobiPivotRound
    rw [show stop.arithmetic = _ from hS]
  obtain ⟨hA,hMR,hMW,hMP⟩ := serialJacobiPivotRound_spec A τ depth
  have hArith : turn.arithmetic = binaryJacobiRound A τ depth := hTurn ▸ hA
  have hMR' : turn.matrixReadBits ≤ 4*jacobiControlMatrixPayload m w := hTurn ▸ hMR
  have hMW' : turn.matrixWrittenBits ≤ jacobiControlMatrixPayload m w := hTurn ▸ hMW
  have hMP' : turn.peakMatrixPayload ≤ jacobiControlMatrixPayload m w := hTurn ▸ hMP
  have hShape : serialJacobiPivotRoundWithStop A depth (serialJacobiStopRegisters A τ).arithmetic = turn := rfl
  cases hQ : (binaryJacobiRound A τ depth).value with
  | none =>
    simp only [serialJacobiProfiledUpdate,hShape,hArith,hQ,binaryJacobiUpdate]
    refine ⟨True.intro,hMR',hMW',hMP',?_,?_,?_⟩
    · exact hSR.trans (Nat.le_add_right _ _)
    · exact hSW.trans (Nat.le_add_right _ _)
    · exact hSP.trans (le_max_left _ _)
  | some Q =>
    obtain ⟨hl,hLR,hLW,hLP⟩ := serialMatrixMultiply_spec Qᵀ A
    obtain ⟨hc,hCR,hCW,hCP⟩ := serialMatrixMultiply_spec (serialMatrixMultiply Qᵀ A).arithmetic.value Q
    obtain ⟨ha,hAR,hAW,hAP⟩ := serialMatrixMultiply_spec U Q
    simp only [serialJacobiProfiledUpdate,hShape,hArith,hQ,binaryJacobiUpdate]
    refine ⟨?_,hMR',hMW',hMP',?_,?_,?_⟩
    · rw [hc,hl,ha]
    · exact Nat.add_le_add hSR
        ((Nat.add_le_add (Nat.add_le_add hLR hCR) hAR).trans_eq (by ring))
    · exact Nat.add_le_add hSW
        ((Nat.add_le_add (Nat.add_le_add hLW hCW) hAW).trans_eq (by ring))
    · exact max_le ((hSP).trans (le_max_left _ _))
        ((max_le hLP (max_le hCP hAP)).trans (le_max_right _ _))

end LeanPapers.LowRankCuts
