import LeanPapers.LowRankCuts.SerialJacobiMatrixProducts
import Mathlib.Logic.Equiv.Fin.Basic

/-! Row-major fraction tapes for the outer matrices of the binary learner. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

/-- A dense rectangular matrix encoded on a flat sequential tape. -/
structure PackedBinaryMatrix (a b w : ℕ) where
  bits : List Bool

def matrixTapePayload (a b w : ℕ) : ℕ := a*b*registerCellWidth w

def packBinaryMatrix {a b w : ℕ} (A : BinaryMatrix a b w) : PackedBinaryMatrix a b w :=
  ⟨encodeRegisterStore (List.ofFn (fun p : Fin (a*b) =>
    let ij := finProdFinEquiv.symm p
    BinaryCell.scalar (A ij.1 ij.2)))⟩

@[simp] theorem packBinaryMatrix_length {a b w : ℕ} (A : BinaryMatrix a b w) :
    (packBinaryMatrix A).bits.length = matrixTapePayload a b w := by
  simp [packBinaryMatrix,matrixTapePayload]

private def scalarOrZero {w : ℕ} : Option (BinaryCell w) → BinaryFraction w
  | some (.scalar x) => x
  | _ => binaryFractionZero w

/-- Address a matrix cell by scanning the actual row-major Boolean tape. -/
def readPackedBinaryMatrix {a b w : ℕ} (A : PackedBinaryMatrix a b w) (i : Fin a) (j : Fin b) :
    SerialAccess (BinaryFraction w) :=
  let cell := serialReadRegister w (finProdFinEquiv (i,j)).val A.bits
  ⟨scalarOrZero cell.value,cell.scanned⟩

theorem readPackedBinaryMatrix_spec {a b w : ℕ} (A : BinaryMatrix a b w) (i : Fin a) (j : Fin b) :
    let out := readPackedBinaryMatrix (packBinaryMatrix A) i j
    out.value = A i j ∧ out.scanned ≤ matrixTapePayload a b w := by
  let r (p : Fin (a*b)) : BinaryCell w :=
    let ij := finProdFinEquiv.symm p
    .scalar (A ij.1 ij.2)
  let p := finProdFinEquiv (i,j)
  have hList : (List.ofFn r)[p.val]? = some (.scalar (A i j)) := by
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    change some (r p) = _
    simp only [r,p,Equiv.symm_apply_apply]
  obtain ⟨hv,hs⟩ := serialReadRegister_spec p.val (List.ofFn r)
  change scalarOrZero (serialReadRegister w p.val (encodeRegisterStore (List.ofFn r))).value = A i j ∧
    (serialReadRegister w p.val (encodeRegisterStore (List.ofFn r))).scanned ≤ matrixTapePayload a b w
  rw [hv,hList]
  exact ⟨rfl,by simpa [matrixTapePayload] using hs⟩

/-- Perform a contraction using serial reads of both input matrices and the
existing serial arithmetic register tape. -/
def packedMatrixMultiplyEntry {a m b w : ℕ}
    (A : PackedBinaryMatrix a m w) (B : PackedBinaryMatrix m b w) (i : Fin a) (j : Fin b) :
    SerialKernelWork (Option (BinaryFraction w)) :=
  let left := Vector.ofFn (fun k => readPackedBinaryMatrix A i k)
  let right := Vector.ofFn (fun k => readPackedBinaryMatrix B k j)
  let row : BinaryMatrix 1 m w := fun _ k => (left.get k).value
  let col : BinaryMatrix m 1 w := fun k _ => (right.get k).value
  let dot := serialMatrixMultiplyEntry row col 0 0
  ⟨dot.arithmetic,dot.readBits+(∑ k, ((left.get k).scanned+(right.get k).scanned)),
    dot.writtenBits,dot.peakRegisterBits+2*m*registerCellWidth w⟩

def packedMatrixEntryReadBound (a m b w : ℕ) : ℕ :=
  serialMatrixEntryReads m w + m*(matrixTapePayload a m w+matrixTapePayload m b w)

def packedMatrixEntryPeakBound (m w : ℕ) : ℕ :=
  serialMatrixEntryPayload m w + 2*m*registerCellWidth w

theorem packedMatrixMultiplyEntry_spec {a m b w : ℕ}
    (A : BinaryMatrix a m w) (B : BinaryMatrix m b w) (i : Fin a) (j : Fin b) :
    let out := packedMatrixMultiplyEntry (packBinaryMatrix A) (packBinaryMatrix B) i j
    out.arithmetic = binaryMatrixMultiplyEntry A B i j ∧
      out.readBits ≤ packedMatrixEntryReadBound a m b w ∧
      out.writtenBits ≤ serialMatrixEntryPayload m w ∧
      out.peakRegisterBits ≤ packedMatrixEntryPeakBound m w := by
  let left := Vector.ofFn (fun k => readPackedBinaryMatrix (packBinaryMatrix A) i k)
  let right := Vector.ofFn (fun k => readPackedBinaryMatrix (packBinaryMatrix B) k j)
  let row : BinaryMatrix 1 m w := fun _ k => (left.get k).value
  let col : BinaryMatrix m 1 w := fun k _ => (right.get k).value
  have hL (k : Fin m) : left.get k = readPackedBinaryMatrix (packBinaryMatrix A) i k :=
    Vector.getElem_ofFn k.isLt
  have hR (k : Fin m) : right.get k = readPackedBinaryMatrix (packBinaryMatrix B) k j :=
    Vector.getElem_ofFn k.isLt
  obtain ⟨he,hr,hw,hp⟩ := serialMatrixMultiplyEntry_spec row col 0 0
  have hRow : row 0 = A i := by
    funext k
    change (left.get k).value = A i k
    rw [hL]
    exact (readPackedBinaryMatrix_spec A i k).1
  have hCol : (fun k => col k 0) = fun k => B k j := by
    funext k
    change (right.get k).value = B k j
    rw [hR]
    exact (readPackedBinaryMatrix_spec B k j).1
  have hArithmetic : binaryMatrixMultiplyEntry row col 0 0 = binaryMatrixMultiplyEntry A B i j := by
    unfold binaryMatrixMultiplyEntry
    rw [hRow,hCol]
  refine ⟨he.trans hArithmetic, Nat.add_le_add hr ?_,hw,Nat.add_le_add_right hp _⟩
  calc
    _ ≤ ∑ _k : Fin m, (matrixTapePayload a m w+matrixTapePayload m b w) := by
      apply Finset.sum_le_sum
      intro k _
      rw [hL,hR]
      exact Nat.add_le_add (readPackedBinaryMatrix_spec A i k).2 (readPackedBinaryMatrix_spec B k j).2
    _ = _ := by simp

def materializePackedEntries {I : Type*} {w : ℕ} (run : I → SerialKernelWork (Option (BinaryFraction w))) :
    List I → SerialKernelWork (List Bool)
  | [] => ⟨⟨[],0⟩,0,0,0⟩
  | i::is =>
    let row := run i
    let tail := materializePackedEntries run is
    let bits := encodeRegisterCell (.scalar (row.arithmetic.value.getD (binaryFractionZero w)))
    ⟨⟨bits ++ tail.arithmetic.value,row.arithmetic.gates+tail.arithmetic.gates⟩,
      row.readBits+tail.readBits,row.writtenBits+registerCellWidth w+tail.writtenBits,
      max row.peakRegisterBits tail.peakRegisterBits⟩

private theorem materializePackedEntries_spec {I : Type*} {w : ℕ}
    (run : I → SerialKernelWork (Option (BinaryFraction w))) (rows : List I)
    (R W P : ℕ) (h : ∀ i, (run i).readBits ≤ R ∧ (run i).writtenBits ≤ W ∧ (run i).peakRegisterBits ≤ P) :
    let out := materializePackedEntries run rows
    out.arithmetic.value = encodeRegisterStore (rows.map (fun i =>
      .scalar ((run i).arithmetic.value.getD (binaryFractionZero w)))) ∧
    out.arithmetic.gates = (rows.map (fun i => (run i).arithmetic.gates)).sum ∧
    out.readBits ≤ rows.length*R ∧ out.writtenBits ≤ rows.length*(W+registerCellWidth w) ∧
    out.peakRegisterBits ≤ P := by
  induction rows with
  | nil => simp [materializePackedEntries,encodeRegisterStore]
  | cons i is ih =>
    rcases ih with ⟨hV,hG,hR,hW,hP⟩
    rcases h i with ⟨hr,hw,hp⟩
    simp only [materializePackedEntries,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    refine ⟨?_,by rw [hG],?_,?_,max_le hp hP⟩
    · change _ ++ (materializePackedEntries run is).arithmetic.value =
        _ ++ encodeRegisterStore (is.map fun j => .scalar ((run j).arithmetic.value.getD (binaryFractionZero w)))
      rw [hV]
    · exact (Nat.add_le_add hr hR).trans_eq (Nat.add_comm ..)
    · exact (Nat.add_le_add (Nat.add_le_add_right hw _) hW).trans_eq (Nat.add_comm ..)

/-- Materialize the complete product, retaining the input tapes, output
prefix, and the per-contraction register store. The peak is measured in
fraction payload bits, and includes a copy of the output for assembly. -/
def packedMatrixMultiply {a m b w : ℕ} (A : PackedBinaryMatrix a m w) (B : PackedBinaryMatrix m b w) :
    SerialKernelWork (PackedBinaryMatrix a b w) :=
  let rows := List.ofFn (fun i : Fin (a*b) => i)
  let result := materializePackedEntries (fun k =>
    let ij := finProdFinEquiv.symm k
    packedMatrixMultiplyEntry A B ij.1 ij.2) rows
  ⟨⟨⟨result.arithmetic.value⟩,result.arithmetic.gates⟩,result.readBits,result.writtenBits,
    A.bits.length+B.bits.length+2*result.arithmetic.value.length+result.peakRegisterBits⟩

def packedMatrixMultiplyPeakBound (a m b w : ℕ) : ℕ :=
  matrixTapePayload a m w+matrixTapePayload m b w+2*matrixTapePayload a b w+packedMatrixEntryPeakBound m w

private theorem vectorGetPack {l : ℕ} {T : Type*} (f : Fin l → T) (i : Fin l) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem packedMatrixMultiply_spec {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w) :
    let out := packedMatrixMultiply (packBinaryMatrix A) (packBinaryMatrix B)
    out.arithmetic.value = packBinaryMatrix (binaryMatrixMultiply A B).value ∧
    out.arithmetic.gates = (binaryMatrixMultiply A B).gates ∧
    out.readBits ≤ (a*b)*packedMatrixEntryReadBound a m b w ∧
    out.writtenBits ≤ (a*b)*(serialMatrixEntryPayload m w+registerCellWidth w) ∧
    out.peakRegisterBits ≤ packedMatrixMultiplyPeakBound a m b w := by
  let run (k : Fin (a*b)) :=
    let ij := finProdFinEquiv.symm k
    packedMatrixMultiplyEntry (packBinaryMatrix A) (packBinaryMatrix B) ij.1 ij.2
  let e : Fin a × Fin b ≃ Fin (a*b) := finProdFinEquiv
  let rows := List.ofFn (fun i : Fin (a*b) => i)
  have h (k : Fin (a*b)) := packedMatrixMultiplyEntry_spec A B (e.symm k).1 (e.symm k).2
  obtain ⟨hV,hG,hR,hW,hP⟩ := materializePackedEntries_spec run rows _ _ _ (fun k => (h k).2)
  have hMM : binaryMatrixMultiply A B =
      ⟨fun i j => (binaryMatrixMultiplyEntry A B i j).value.getD (binaryFractionZero w),
        ∑ i, ∑ j, (binaryMatrixMultiplyEntry A B i j).gates⟩ := by
    simp only [binaryMatrixMultiply,vectorGetPack]
  have hValue : (packedMatrixMultiply (packBinaryMatrix A) (packBinaryMatrix B)).arithmetic.value =
      packBinaryMatrix (binaryMatrixMultiply A B).value := by
    change PackedBinaryMatrix.mk (materializePackedEntries run rows).arithmetic.value = _
    rw [hV]
    simp only [packBinaryMatrix,rows,List.map_ofFn]
    congr 2
    apply congrArg List.ofFn
    funext k
    have he := (h k).1
    change (run k).arithmetic = _ at he
    simp only [Function.comp_apply,he,hMM]
    rfl
  refine ⟨hValue,?_,?_,?_,?_⟩
  · change (materializePackedEntries run rows).arithmetic.gates = _
    rw [hG]
    simp only [rows,List.map_ofFn, Function.comp_apply,List.sum_ofFn,hMM]
    rw [← Fintype.sum_prod_type (fun ij : Fin a × Fin b => (binaryMatrixMultiplyEntry A B ij.1 ij.2).gates)]
    apply Fintype.sum_equiv e.symm
    intro k
    have he := congrArg BinaryWork.gates (h k).1
    exact he
  · simpa only [packedMatrixMultiply,rows,List.length_ofFn] using hR
  · simpa only [packedMatrixMultiply,rows,List.length_ofFn] using hW
  · change (packBinaryMatrix A).bits.length+(packBinaryMatrix B).bits.length+
      2*(packedMatrixMultiply (packBinaryMatrix A) (packBinaryMatrix B)).arithmetic.value.bits.length+
      (materializePackedEntries run rows).peakRegisterBits ≤ _
    rw [hValue,packBinaryMatrix_length,packBinaryMatrix_length,packBinaryMatrix_length]
    exact Nat.add_le_add_left hP _

end LeanPapers.LowRankCuts
