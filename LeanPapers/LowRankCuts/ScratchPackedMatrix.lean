import LeanPapers.LowRankCuts.SerialScratchRegisterReplay
import LeanPapers.LowRankCuts.SerialPackedMatrix

/-! Packed matrix contractions that actually execute the scalar scratch arenas. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

/-- Preserve arithmetic and serial traffic while reserving an additional arena. -/
structure PackedScratchMatch {A : Type*} (out ref : SerialKernelWork A) (extra : ℕ) : Prop where
  arithmetic : out.arithmetic = ref.arithmetic
  readBits : out.readBits = ref.readBits
  writtenBits : out.writtenBits = ref.writtenBits
  peakBits : out.peakRegisterBits ≤ ref.peakRegisterBits+extra

private def dotScalar {w : ℕ} : Option (BinaryCell w) → Option (BinaryFraction w)
  | some (.scalar x) => some x
  | _ => none

def scratchSerialMatrixMultiplyEntry {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w)
    (i : Fin a) (j : Fin b) : SerialKernelWork (Option (BinaryFraction w)) :=
  let trace := dotProductTrace w (A i) (fun k => B k j) m (finiteCoordinateTape m)
  let replay := serialScratchRegisterReplay trace []
  match replay.tape with
  | none => ⟨⟨none,replay.arithmeticGates⟩,replay.readBits,replay.writtenBits,replay.peakRegisterBits⟩
  | some tape =>
    let out := serialReadRegister w 0 tape
    ⟨⟨dotScalar out.value,replay.arithmeticGates⟩,replay.readBits+out.scanned,
      replay.writtenBits,replay.peakRegisterBits⟩

theorem scratchSerialMatrixMultiplyEntry_spec {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w)
    (i : Fin a) (j : Fin b) :
    PackedScratchMatch (scratchSerialMatrixMultiplyEntry A B i j) (serialMatrixMultiplyEntry A B i j)
      (serialRegisterScratchArena w) := by
  let trace := dotProductTrace w (A i) (fun k => B k j) m (finiteCoordinateTape m)
  obtain ⟨ht,hg,hr,hw,hp⟩ := serialScratchRegisterReplay_matches trace []
  have ht' : (serialScratchRegisterReplay trace []).tape = (serialRegisterReplay trace []).tape := ht
  cases h : (serialRegisterReplay trace []).tape with
  | none =>
    have hn : (serialScratchRegisterReplay trace []).tape = none := ht'.trans h
    simp only [scratchSerialMatrixMultiplyEntry,serialMatrixMultiplyEntry,show dotProductTrace w (A i)
      (fun k => B k j) m (finiteCoordinateTape m) = trace from rfl,hn,h]
    exact ⟨by rw [hg],hr,hw,hp⟩
  | some tape =>
    have hn : (serialScratchRegisterReplay trace []).tape = some tape := ht'.trans h
    simp only [scratchSerialMatrixMultiplyEntry,serialMatrixMultiplyEntry,show dotProductTrace w (A i)
      (fun k => B k j) m (finiteCoordinateTape m) = trace from rfl,hn,h]
    exact ⟨by rw [hg]; rfl,congrArg (·+(serialReadRegister w 0 tape).scanned) hr,hw,hp⟩

def scratchPackedMatrixMultiplyEntry {a m b w : ℕ}
    (A : PackedBinaryMatrix a m w) (B : PackedBinaryMatrix m b w) (i : Fin a) (j : Fin b) :
    SerialKernelWork (Option (BinaryFraction w)) :=
  let left := Vector.ofFn (fun k => readPackedBinaryMatrix A i k)
  let right := Vector.ofFn (fun k => readPackedBinaryMatrix B k j)
  let row : BinaryMatrix 1 m w := fun _ k => (left.get k).value
  let col : BinaryMatrix m 1 w := fun k _ => (right.get k).value
  let dot := scratchSerialMatrixMultiplyEntry row col 0 0
  ⟨dot.arithmetic,dot.readBits+(∑ k, ((left.get k).scanned+(right.get k).scanned)),
    dot.writtenBits,dot.peakRegisterBits+2*m*registerCellWidth w⟩

theorem scratchPackedMatrixMultiplyEntry_spec {a m b w : ℕ}
    (A : PackedBinaryMatrix a m w) (B : PackedBinaryMatrix m b w) (i : Fin a) (j : Fin b) :
    PackedScratchMatch (scratchPackedMatrixMultiplyEntry A B i j) (packedMatrixMultiplyEntry A B i j)
      (serialRegisterScratchArena w) := by
  let row : BinaryMatrix 1 m w := fun _ k => ((Vector.ofFn (fun k => readPackedBinaryMatrix A i k)).get k).value
  let col : BinaryMatrix m 1 w := fun k _ => ((Vector.ofFn (fun k => readPackedBinaryMatrix B k j)).get k).value
  obtain ⟨he,hr,hw,hp⟩ := scratchSerialMatrixMultiplyEntry_spec row col 0 0
  refine ⟨he,congrArg (·+_) hr,hw,?_⟩
  change (scratchSerialMatrixMultiplyEntry row col 0 0).peakRegisterBits+2*m*registerCellWidth w ≤
    (serialMatrixMultiplyEntry row col 0 0).peakRegisterBits+2*m*registerCellWidth w+serialRegisterScratchArena w
  omega

private theorem materializePackedEntries_matches {I : Type*} {w : ℕ}
    (out old : I → SerialKernelWork (Option (BinaryFraction w))) (rows : List I) (δ : ℕ)
    (h : ∀ i, PackedScratchMatch (out i) (old i) δ) :
    PackedScratchMatch (materializePackedEntries out rows) (materializePackedEntries old rows) δ := by
  induction rows with
  | nil => exact ⟨rfl,rfl,rfl,Nat.zero_le _⟩
  | cons i rest ih =>
    obtain ⟨he,hr,hw,hp⟩ := h i
    obtain ⟨he',hr',hw',hp'⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · simp only [materializePackedEntries,he,he']
    · simp only [materializePackedEntries,hr,hr']
    · simp only [materializePackedEntries,hw,hw']
    · change max (out i).peakRegisterBits (materializePackedEntries out rest).peakRegisterBits ≤
        max (old i).peakRegisterBits (materializePackedEntries old rest).peakRegisterBits+δ
      exact max_le (hp.trans (Nat.add_le_add_right (le_max_left _ _) _))
        (hp'.trans (Nat.add_le_add_right (le_max_right _ _) _))

def scratchPackedMatrixMultiply {a m b w : ℕ} (A : PackedBinaryMatrix a m w) (B : PackedBinaryMatrix m b w) :
    SerialKernelWork (PackedBinaryMatrix a b w) :=
  let rows := List.ofFn (fun i : Fin (a*b) => i)
  let result := materializePackedEntries (fun k =>
    let ij := finProdFinEquiv.symm k
    scratchPackedMatrixMultiplyEntry A B ij.1 ij.2) rows
  ⟨⟨⟨result.arithmetic.value⟩,result.arithmetic.gates⟩,result.readBits,result.writtenBits,
    A.bits.length+B.bits.length+2*result.arithmetic.value.length+result.peakRegisterBits⟩

theorem scratchPackedMatrixMultiply_spec {a m b w : ℕ} (A : PackedBinaryMatrix a m w) (B : PackedBinaryMatrix m b w) :
    PackedScratchMatch (scratchPackedMatrixMultiply A B) (packedMatrixMultiply A B)
      (serialRegisterScratchArena w) := by
  let rows := List.ofFn (fun i : Fin (a*b) => i)
  let new (k : Fin (a*b)) := scratchPackedMatrixMultiplyEntry A B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let old (k : Fin (a*b)) := packedMatrixMultiplyEntry A B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let r := materializePackedEntries new rows
  let s := materializePackedEntries old rows
  obtain ⟨he,hr,hw,hp⟩ := materializePackedEntries_matches new old rows _ (fun k => scratchPackedMatrixMultiplyEntry_spec A B _ _)
  change r.arithmetic = s.arithmetic at he
  change r.peakRegisterBits ≤ s.peakRegisterBits+_ at hp
  refine ⟨?_,hr,hw,?_⟩
  · change BinaryWork.mk (PackedBinaryMatrix.mk r.arithmetic.value) r.arithmetic.gates =
      BinaryWork.mk (PackedBinaryMatrix.mk s.arithmetic.value) s.arithmetic.gates
    rw [he]
  · change A.bits.length+B.bits.length+2*r.arithmetic.value.length+r.peakRegisterBits ≤
      A.bits.length+B.bits.length+2*s.arithmetic.value.length+s.peakRegisterBits+serialRegisterScratchArena w
    rw [he]
    exact (Nat.add_le_add_left hp _).trans_eq (by ring)

end LeanPapers.LowRankCuts
