import LeanPapers.LowRankCuts.SerialJacobiMatrixProducts

/-! The Jacobi off-diagonal energy test uses the same contraction replay
as a dense matrix entry, with a checked serial register store. -/

namespace LeanPapers.LowRankCuts

private def energyRegisterOperand {m w : ℕ} (A : BinaryMatrix m m w)
    (k : Fin (m*m)) : BinaryFraction w :=
  let ij := finProdFinEquiv.symm k
  if ij.1 = ij.2 then binaryFractionZero w else A ij.1 ij.2

/-- Reuse the serial register replay for the actual off-diagonal energy
trace, including its final scalar read. -/
def serialJacobiEnergyRegisters {m w : ℕ} (A : BinaryMatrix m m w) :
    SerialKernelWork (Option (BinaryFraction w)) :=
  let a : BinaryMatrix 1 (m*m) w := fun _ k => energyRegisterOperand A k
  let b : BinaryMatrix (m*m) 1 w := fun k _ => energyRegisterOperand A k
  serialMatrixMultiplyEntry a b 0 0

theorem serialJacobiEnergyRegisters_spec {m w : ℕ} (A : BinaryMatrix m m w) :
    let out := serialJacobiEnergyRegisters A
    out.arithmetic = binaryOffEnergy A ∧
      out.readBits ≤ serialMatrixEntryReads (m*m) w ∧
      out.writtenBits ≤ serialMatrixEntryPayload (m*m) w ∧
      out.peakRegisterBits ≤ serialMatrixEntryPayload (m*m) w := by
  let a : BinaryMatrix 1 (m*m) w := fun _ k => energyRegisterOperand A k
  let b : BinaryMatrix (m*m) 1 w := fun k _ => energyRegisterOperand A k
  exact serialMatrixMultiplyEntry_spec a b 0 0

/-- The stopping decision preserves its threshold arithmetic and comparison,
with explicit serial traffic and payload for the energy trace. -/
def serialJacobiStopRegisters {m w : ℕ} (A : BinaryMatrix m m w) (τ : BinaryFraction w) :
    SerialKernelWork (Option Bool) :=
  let E := serialJacobiEnergyRegisters A
  let T := RationalOp.mul.execute τ τ
  let out := match E.arithmetic.value,T.value with
    | some e,some t =>
      let c := binaryFractionLt t e
      ⟨some (!c.value),E.arithmetic.gates+T.gates+c.gates+1⟩
    | _,_ => ⟨none,E.arithmetic.gates+T.gates⟩
  ⟨out,E.readBits,E.writtenBits,E.peakRegisterBits⟩

theorem serialJacobiStopRegisters_spec {m w : ℕ} (A : BinaryMatrix m m w) (τ : BinaryFraction w) :
    let out := serialJacobiStopRegisters A τ
    out.arithmetic = binaryJacobiStop A τ ∧
      out.readBits ≤ serialMatrixEntryReads (m*m) w ∧
      out.writtenBits ≤ serialMatrixEntryPayload (m*m) w ∧
      out.peakRegisterBits ≤ serialMatrixEntryPayload (m*m) w := by
  obtain ⟨hv,hr,hw,hp⟩ := serialJacobiEnergyRegisters_spec A
  refine ⟨?_,hr,hw,hp⟩
  simp only [serialJacobiStopRegisters,binaryJacobiStop,hv]
  cases (binaryOffEnergy A).value <;> cases (RationalOp.mul.execute τ τ).value <;> rfl

end LeanPapers.LowRankCuts
