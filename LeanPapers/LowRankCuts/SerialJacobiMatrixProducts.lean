import LeanPapers.LowRankCuts.SerialRegisterStore
import LeanPapers.LowRankCuts.BinaryJacobiProducts

/-! Run the Jacobi matrix-product traces with the serial register tape.
Matrix representation, pivot selection, and arithmetic remain separate
from the traffic and peak register payload counted here. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

structure SerialKernelWork (A : Type*) where
  arithmetic : BinaryWork A
  readBits : ℕ
  writtenBits : ℕ
  peakRegisterBits : ℕ

private def matrixResultScalar {w : ℕ} : Option (BinaryCell w) → Option (BinaryFraction w)
  | some (.scalar x) => some x
  | _ => none

/-- Replay the actual dot-product trace and fetch the result from address
zero on its serial tape. -/
def serialMatrixMultiplyEntry {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w)
    (i : Fin a) (j : Fin b) : SerialKernelWork (Option (BinaryFraction w)) :=
  let trace := dotProductTrace w (A i) (fun k => B k j) m (finiteCoordinateTape m)
  let replay := serialRegisterReplay trace []
  match replay.tape with
  | none => ⟨⟨none,replay.arithmeticGates⟩,replay.readBits,replay.writtenBits,replay.peakRegisterBits⟩
  | some tape =>
    let out := serialReadRegister w 0 tape
    ⟨⟨matrixResultScalar out.value,replay.arithmeticGates⟩,replay.readBits+out.scanned,
      replay.writtenBits,replay.peakRegisterBits⟩

def serialMatrixEntryPayload (m w : ℕ) : ℕ := (4*m+1)*registerCellWidth w

def serialMatrixEntryReads (m w : ℕ) : ℕ := (2*(4*m+1)+1)*serialMatrixEntryPayload m w

theorem serialMatrixMultiplyEntry_spec {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w)
    (i : Fin a) (j : Fin b) :
    let out := serialMatrixMultiplyEntry A B i j
    out.arithmetic = binaryMatrixMultiplyEntry A B i j ∧
      out.readBits ≤ serialMatrixEntryReads m w ∧
      out.writtenBits ≤ serialMatrixEntryPayload m w ∧
      out.peakRegisterBits ≤ serialMatrixEntryPayload m w := by
  let trace := dotProductTrace w (A i) (fun k => B k j) m (finiteCoordinateTape m)
  let replay := serialRegisterReplay trace []
  let old := binaryReplay trace []
  have hReplay : serialRegisterReplay (dotProductTrace w (A i) (fun k => B k j) m
      (finiteCoordinateTape m)) [] = replay := rfl
  have hLen : trace.length = 4*m+1 := dotProductTrace_length _ _ _ _ _
  obtain ⟨hTape,hGate,hRead,hWrite,hPeak⟩ := serialRegisterReplay_spec trace []
  change replay.tape = old.value.map encodeRegisterStore at hTape
  change replay.arithmeticGates = old.gates at hGate
  change replay.readBits ≤ (2*trace.length)*((0+trace.length)*registerCellWidth w) at hRead
  change replay.writtenBits ≤ trace.length*registerCellWidth w at hWrite
  change replay.peakRegisterBits ≤ (0+trace.length)*registerCellWidth w at hPeak
  rw [hLen,zero_add] at hRead hPeak
  rw [hLen] at hWrite
  have hRead' : replay.readBits+serialMatrixEntryPayload m w ≤ serialMatrixEntryReads m w :=
    (Nat.add_le_add_right hRead _).trans_eq (by unfold serialMatrixEntryReads serialMatrixEntryPayload; ring)
  change (serialMatrixMultiplyEntry A B i j).arithmetic =
      ⟨old.value.bind (readBinaryScalar · 0),old.gates⟩ ∧
    (serialMatrixMultiplyEntry A B i j).readBits ≤ _ ∧
    (serialMatrixMultiplyEntry A B i j).writtenBits ≤ _ ∧
    (serialMatrixMultiplyEntry A B i j).peakRegisterBits ≤ _
  cases hv : old.value with
  | none =>
    have ht : replay.tape = none := by rw [hTape,hv,Option.map_none]
    simpa only [serialMatrixMultiplyEntry,hReplay,ht,hv,
      hGate,Option.bind_none,true_and] using
      And.intro ((Nat.le_add_right _ _).trans hRead') (And.intro hWrite hPeak)
  | some regs =>
    have ht : replay.tape = some (encodeRegisterStore regs) := by rw [hTape,hv,Option.map_some]
    obtain ⟨hget,hload⟩ := serialReadRegister_spec 0 regs
    have hget' : matrixResultScalar regs[0]? = readBinaryScalar regs 0 := by
      unfold matrixResultScalar readBinaryScalar
      cases regs[0]? with
      | none => rfl
      | some val => cases val <;> rfl
    have hFinal : (encodeRegisterStore regs).length ≤ replay.peakRegisterBits :=
      serialRegisterReplay_result_within_peak trace [] _ ht
    simpa only [serialMatrixMultiplyEntry,hReplay,ht,hv,
      Option.bind_some,hGate,hget,hget',true_and] using
      And.intro ((Nat.add_le_add_left (hload.trans (hFinal.trans hPeak)) _).trans hRead')
        (And.intro hWrite hPeak)

/-- Dense multiplication uses one register replay per output entry. The
peak counter takes the maximum of these stores, and traffic is summed. -/
def serialMatrixMultiply {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w) :
    SerialKernelWork (BinaryMatrix a b w) :=
  let entry i j := serialMatrixMultiplyEntry A B i j
  ⟨⟨fun i j => (entry i j).arithmetic.value.getD (binaryFractionZero w),
    ∑ i, ∑ j, (entry i j).arithmetic.gates⟩,
    ∑ i, ∑ j, (entry i j).readBits,
    ∑ i, ∑ j, (entry i j).writtenBits,
    Finset.univ.sup fun i : Fin a => Finset.univ.sup fun j : Fin b => (entry i j).peakRegisterBits⟩

private theorem vector_get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem serialMatrixMultiply_spec {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w) :
    let out := serialMatrixMultiply A B
    out.arithmetic = binaryMatrixMultiply A B ∧
      out.readBits ≤ a*b*serialMatrixEntryReads m w ∧
      out.writtenBits ≤ a*b*serialMatrixEntryPayload m w ∧
      out.peakRegisterBits ≤ serialMatrixEntryPayload m w := by
  have h (i : Fin a) (j : Fin b) := serialMatrixMultiplyEntry_spec A B i j
  have he (i : Fin a) (j : Fin b) := (h i j).1
  have bound {u : Fin a → Fin b → ℕ} {K : ℕ} (hu : ∀ i j, u i j ≤ K) :
      (∑ i, ∑ j, u i j) ≤ a*b*K := by
    exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hu i j))).trans_eq
      (by simp [mul_assoc])
  refine ⟨?_,bound (fun i j => (h i j).2.1),bound (fun i j => (h i j).2.2.1),?_⟩
  · simp only [serialMatrixMultiply,binaryMatrixMultiply,vector_get_ofFn,he]
  · change ((Finset.univ : Finset (Fin a)).sup fun i =>
        (Finset.univ : Finset (Fin b)).sup fun j => (serialMatrixMultiplyEntry A B i j).peakRegisterBits) ≤ _
    exact Finset.sup_le (fun i _ => Finset.sup_le (fun j _ => (h i j).2.2.2))

/-- A Jacobi step keeps the original rotation selection and runs its three
matrix products through the serial register executor. -/
def serialJacobiMatrixProducts {m w : ℕ} (B U : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    SerialKernelWork (Option (BinaryMatrix m m w × BinaryMatrix m m w)) :=
  let rotation := binaryJacobiRound B τ depth
  match rotation.value with
  | none => ⟨⟨none,rotation.gates⟩,0,0,0⟩
  | some Q =>
    let left := serialMatrixMultiply Qᵀ B
    let conjugate := serialMatrixMultiply left.arithmetic.value Q
    let accumulated := serialMatrixMultiply U Q
    ⟨⟨some (conjugate.arithmetic.value,accumulated.arithmetic.value),
      rotation.gates+left.arithmetic.gates+conjugate.arithmetic.gates+accumulated.arithmetic.gates⟩,
      left.readBits+conjugate.readBits+accumulated.readBits,
      left.writtenBits+conjugate.writtenBits+accumulated.writtenBits,
      max left.peakRegisterBits (max conjugate.peakRegisterBits accumulated.peakRegisterBits)⟩

theorem serialJacobiMatrixProducts_spec {m w : ℕ} (B U : BinaryMatrix m m w)
    (τ : BinaryFraction w) (depth : ℕ) :
    let out := serialJacobiMatrixProducts B U τ depth
    out.arithmetic = binaryJacobiUpdate B U τ depth ∧
      out.readBits ≤ 3*(m*m*serialMatrixEntryReads m w) ∧
      out.writtenBits ≤ 3*(m*m*serialMatrixEntryPayload m w) ∧
      out.peakRegisterBits ≤ serialMatrixEntryPayload m w := by
  cases h : (binaryJacobiRound B τ depth).value with
  | none => simp [serialJacobiMatrixProducts,binaryJacobiUpdate,h]
  | some Q =>
    have hl := serialMatrixMultiply_spec Qᵀ B
    have hc := serialMatrixMultiply_spec (serialMatrixMultiply Qᵀ B).arithmetic.value Q
    have ha := serialMatrixMultiply_spec U Q
    simp only [serialJacobiMatrixProducts,binaryJacobiUpdate,h]
    refine ⟨?_,?_,?_,max_le hl.2.2.2 (max_le hc.2.2.2 ha.2.2.2)⟩
    · rw [hc.1,hl.1,ha.1]
    · exact (Nat.add_le_add (Nat.add_le_add hl.2.1 hc.2.1) ha.2.1).trans_eq (by ring)
    · exact (Nat.add_le_add (Nat.add_le_add hl.2.2.1 hc.2.2.1) ha.2.2.1).trans_eq (by ring)

end LeanPapers.LowRankCuts
