import LeanPapers.LowRankCuts.SerialJacobiPivotSearch

/-! The normal Jacobi round with its pivot and selected coefficients read
from one packed outer matrix. The existing stopping test and rational
rotation arithmetic retain their original cost models. -/

namespace LeanPapers.LowRankCuts

structure SerialJacobiPivotRoundWork (m w : ℕ) where
  arithmetic : BinaryWork (Option (BinaryMatrix m m w))
  matrixReadBits : ℕ
  matrixWrittenBits : ℕ
  peakMatrixPayload : ℕ

def serialJacobiPivotRoundWithStop {m w : ℕ} (A : BinaryMatrix m m w) (depth : ℕ)
    (stop : BinaryWork (Option Bool)) :
    SerialJacobiPivotRoundWork m w :=
  match stop.value with
  | none => ⟨⟨none,stop.gates⟩,0,0,0⟩
  | some true => ⟨⟨some (binaryIdentity m w),stop.gates⟩,0,0,0⟩
  | some false =>
    let tape := serialJacobiMatrixTape A
    let pivot := serialLargestPivot m w tape
    let gates := stop.gates+pivot.arithmetic.gates
    match pivot.arithmetic.value with
    | none => ⟨⟨some (binaryIdentity m w),gates⟩,pivot.readBits,tape.length,tape.length⟩
    | some (p,q) =>
      if h : p ≠ q then
        let off := serialJacobiMatrixRead (w := w) p q tape
        let left := serialJacobiMatrixRead (w := w) p p tape
        let right := serialJacobiMatrixRead (w := w) q q tape
        let scanned := pivot.readBits+off.scanned+left.scanned+right.scanned
        match off.value,left.value,right.value with
        | some b,some a,some c =>
          let coeff := binaryJacobiCoefficients b a c depth
          ⟨⟨coeff.value.map (fun (c,s) => binaryPivotMatrix h c s),gates+coeff.gates+m^2⟩,
            scanned,tape.length,tape.length⟩
        | _,_,_ => ⟨⟨none,gates⟩,scanned,tape.length,tape.length⟩
      else ⟨⟨none,gates⟩,pivot.readBits,tape.length,tape.length⟩

def serialJacobiPivotRound {m w : ℕ} (A : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    SerialJacobiPivotRoundWork m w :=
  serialJacobiPivotRoundWithStop A depth (binaryJacobiStop A τ)

/-- On the actual Jacobi branch, the serial pivot uses one entire packed
read and at most three coefficient scans, with a single matrix payload. -/
theorem serialJacobiPivotRound_spec {m w : ℕ} (A : BinaryMatrix m m w)
    (τ : BinaryFraction w) (depth : ℕ) :
    let out := serialJacobiPivotRound A τ depth
    let M := m*m*registerCellWidth w
    out.arithmetic = binaryJacobiRound A τ depth ∧
      out.matrixReadBits ≤ 4*M ∧
      out.matrixWrittenBits ≤ M ∧
      out.peakMatrixPayload ≤ M := by
  let tape := serialJacobiMatrixTape A
  obtain ⟨hPivot,hRead⟩ := serialLargestPivot_spec A
  have hLen : tape.length = m*m*registerCellWidth w := serialJacobiMatrixTape_length A
  cases hStop : (binaryJacobiStop A τ).value with
  | none => simp [serialJacobiPivotRound,serialJacobiPivotRoundWithStop,binaryJacobiRound,hStop]
  | some branch =>
    cases branch with
    | true => simp [serialJacobiPivotRound,serialJacobiPivotRoundWithStop,binaryJacobiRound,hStop]
    | false =>
      cases hP : (binaryLargestPivot A).value with
      | none =>
        simp only [serialJacobiPivotRound,serialJacobiPivotRoundWithStop,binaryJacobiRound,hStop,hPivot,hP,hRead,serialJacobiMatrixTape_length,
          true_and,le_refl,and_true]
        omega
      | some pair =>
        obtain ⟨p,q⟩ := pair
        by_cases hpq : p ≠ q
        · obtain ⟨hoff,hoffR⟩ := serialJacobiMatrixRead_spec A p q
          obtain ⟨hleft,hleftR⟩ := serialJacobiMatrixRead_spec A p p
          obtain ⟨hright,hrightR⟩ := serialJacobiMatrixRead_spec A q q
          simp only [serialJacobiPivotRound,serialJacobiPivotRoundWithStop,binaryJacobiRound,hStop,hPivot,hP,dif_pos hpq,hoff,hleft,hright,hRead,
            serialJacobiMatrixTape_length,true_and,le_refl,and_true]
          rw [serialJacobiMatrixTape_length] at hoffR hleftR hrightR
          omega
        · simp only [serialJacobiPivotRound,serialJacobiPivotRoundWithStop,binaryJacobiRound,hStop,hPivot,hP,dif_neg hpq,hRead,
            serialJacobiMatrixTape_length,true_and,le_refl,and_true]
          omega

end LeanPapers.LowRankCuts
