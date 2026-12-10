import LeanPapers.LowRankCuts.SerialPackedPrefix

/-! A materialized packed weak predictor and its longitudinal storage bound. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

structure PackedTerminalModel (n r w : ℕ) where
  archive : PackedPrefixArchive w n r
  coeff : PackedBinaryMatrix 1 (2*r) w

def PackedTerminalModel.pack {n r w : ℕ} (archive : BinaryPrefixArchive w n r)
    (co : Vector (BinaryFraction w) (2*r)) : PackedTerminalModel n r w :=
  ⟨PackedPrefixArchive.pack archive,packBinaryMatrix (fun _ i => co.get i)⟩

def PackedTerminalModel.payloadBits {n r w : ℕ} (model : PackedTerminalModel n r w) : ℕ :=
  model.archive.payloadBits + model.coeff.bits.length

def packedTerminalPayloadBound (n K w : ℕ) : ℕ :=
  n*matrixTapePayload (2*K) K w + matrixTapePayload 1 (2*K) w

theorem PackedTerminalModel.pack_payloadBits_le_of_ranks {w n r K : ℕ}
    {a : BinaryPrefixArchive w n r} (ha : a.RanksAtMost K)
    (co : Vector (BinaryFraction w) (2*r)) :
    (PackedTerminalModel.pack a co).payloadBits ≤ packedTerminalPayloadBound n K w := by
  have hr := ha.rank_le
  apply Nat.add_le_add (PackedPrefixArchive.pack_payloadBits_le_of_ranks ha)
  change (packBinaryMatrix (a := 1) (fun _ i => co.get i)).bits.length ≤ _
  rw [packBinaryMatrix_length]
  unfold matrixTapePayload
  gcongr

theorem PackedTerminalModel.pack_payloadBits_le {w n r K p : ℕ} {chain : PrefixChain n r}
    {a : BinaryPrefixArchive w n r} (ha : a.Encodes chain) (hb : PrefixMapBounds K p chain) (hK : 0 < K)
    (co : Vector (BinaryFraction w) (2*r)) :
    (PackedTerminalModel.pack a co).payloadBits ≤ packedTerminalPayloadBound n K w :=
  pack_payloadBits_le_of_ranks (ha.ranksAtMost hb hK) co

/-- Evaluate the terminal score directly on the packed model. The peak
adds retained model payload to the bound on evaluation workspace. -/
def PackedTerminalModel.evaluate {n r w : ℕ} (model : PackedTerminalModel n r w)
    (order : Equiv.Perm (Fin (n+1))) (x : Cube (Fin (n+1))) : SerialKernelWork (BinaryFraction w) :=
  let y := (fullPrefixEquiv order).symm x
  let prev := model.archive.evaluate (fun i => y i.castSucc)
  let entries := Vector.ofFn (fun i => packedExpansionRead prev.arithmetic.value y i)
  let col : PackedBinaryMatrix (2*r) 1 w := packBinaryMatrix (fun i _ => (entries.get i).value)
  let dot := packedMatrixMultiply model.coeff col
  let scalar := readPackedBinaryMatrix dot.arithmetic.value 0 0
  let half := binaryCheckedOperation .div scalar.value (BinaryFraction.encodeRat w 2)
  let out := binaryClip half.value
  ⟨⟨out.value,prev.arithmetic.gates+2*r+dot.arithmetic.gates+half.gates+out.gates⟩,
    prev.readBits+(∑ i, (entries.get i).scanned)+dot.readBits+scalar.scanned,
    prev.writtenBits+col.bits.length+dot.writtenBits,
    model.payloadBits+max prev.peakRegisterBits (prev.arithmetic.value.bits.length+2*col.bits.length+
      dot.peakRegisterBits+4*registerCellWidth w)⟩

def packedTerminalReadsBound (n K w : ℕ) : ℕ :=
  n*packedPrefixLevelReads K w + (2*K)*matrixTapePayload 1 K w +
    packedMatrixEntryReadBound 1 (2*K) 1 w + matrixTapePayload 1 1 w

def packedTerminalWritesBound (n K w : ℕ) : ℕ :=
  matrixTapePayload 1 1 w + n*packedPrefixLevelWrites K w + matrixTapePayload (2*K) 1 w +
    (serialMatrixEntryPayload (2*K) w+registerCellWidth w)

def packedTerminalPeakBound (n K w : ℕ) : ℕ :=
  packedTerminalPayloadBound n K w + max (matrixTapePayload 1 1 w+packedPrefixLevelPeak K w)
    (matrixTapePayload 1 K w + 2*matrixTapePayload (2*K) 1 w +
      packedMatrixMultiplyPeakBound 1 (2*K) 1 w+4*registerCellWidth w)

private theorem vectorGetTerminal {l : ℕ} {T : Type*} (f : Fin l → T) (i : Fin l) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem PackedTerminalModel.evaluate_spec_of_ranks {n r w K : ℕ}
    {a : BinaryPrefixArchive w n r} (ha : a.RanksAtMost K)
    (co : Vector (BinaryFraction w) (2*r)) (order : Equiv.Perm (Fin (n+1))) (x : Cube (Fin (n+1))) :
    let out := (PackedTerminalModel.pack a co).evaluate order x
    out.arithmetic = binaryScoreFromCoefficientsOn order a co x ∧
      out.readBits ≤ packedTerminalReadsBound n K w ∧
      out.writtenBits ≤ packedTerminalWritesBound n K w ∧
      out.peakRegisterBits ≤ packedTerminalPeakBound n K w := by
  let y := (fullPrefixEquiv order).symm x
  let v := a.evaluate (fun i => y i.castSucc)
  let prev := (PackedPrefixArchive.pack a).evaluate (fun i => y i.castSucc)
  let entries := Vector.ofFn (fun i => packedExpansionRead prev.arithmetic.value y i)
  let row : BinaryMatrix 1 (2*r) w := fun _ i => co.get i
  let col : BinaryMatrix (2*r) 1 w := fun i _ => (entries.get i).value
  let dot := packedMatrixMultiply (packBinaryMatrix row) (packBinaryMatrix col)
  let scalar := readPackedBinaryMatrix dot.arithmetic.value 0 0
  have hr := ha.rank_le
  obtain ⟨hV,hG,hR,hW,hP⟩ := PackedPrefixArchive.evaluate_spec_of_ranks ha (fun i => y i.castSucc)
  change prev.arithmetic.value = packBinaryMatrix (fun _ i => v.value.get i) at hV
  have hLen : prev.arithmetic.value.bits.length = matrixTapePayload 1 r w := by rw [hV,packBinaryMatrix_length]
  have hEnt (i : Fin (2*r)) : (entries.get i).value = binaryCandidateFrom v.value y i ∧
      (entries.get i).scanned ≤ matrixTapePayload 1 r w := by
    unfold entries
    rw [vectorGetTerminal,hV]
    exact packedExpansionRead_spec v.value y i
  have hCol : col = fun i _ => binaryCandidateFrom v.value y i := by funext i _; exact (hEnt i).1
  have hSum : (∑ i, (entries.get i).scanned) ≤ (2*r)*matrixTapePayload 1 r w :=
    (Finset.sum_le_sum (fun i _ => (hEnt i).2)).trans_eq (by simp)
  obtain ⟨hv,hg,hdR,hdW,hdP⟩ := packedMatrixMultiply_spec row col
  change dot.arithmetic.value = _ at hv
  change dot.arithmetic.gates = _ at hg
  have hs := readPackedBinaryMatrix_spec (binaryMatrixMultiply row col).value 0 0
  have hScalar : scalar.value = (binaryMatrixMultiply row col).value 0 0 ∧
      scalar.scanned ≤ matrixTapePayload 1 1 w := by unfold scalar; rw [hv]; exact hs
  change prev.arithmetic.gates = v.gates at hG
  have hRead := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hR hSum) (by simpa only [one_mul,mul_one] using hdR)) hScalar.2
  have hWrite := Nat.add_le_add (Nat.add_le_add hW (packBinaryMatrix_length col).le)
    (by simpa only [one_mul] using hdW)
  refine ⟨?_,hRead.trans ?_,hWrite.trans ?_,?_⟩
  · unfold PackedTerminalModel.evaluate PackedTerminalModel.pack binaryScoreFromCoefficientsOn
    change BinaryWork.mk _ (prev.arithmetic.gates+2*r+dot.arithmetic.gates+_+_) = _
    rw [hG,hg,hScalar.1,hCol]
  · unfold packedTerminalReadsBound packedMatrixEntryReadBound matrixTapePayload serialMatrixEntryReads serialMatrixEntryPayload
    gcongr
  · unfold packedTerminalWritesBound matrixTapePayload serialMatrixEntryPayload
    gcongr
  · change (PackedTerminalModel.pack a co).payloadBits + max prev.peakRegisterBits
      (prev.arithmetic.value.bits.length+2*(packBinaryMatrix col).bits.length+dot.peakRegisterBits+4*registerCellWidth w) ≤ _
    apply Nat.add_le_add (PackedTerminalModel.pack_payloadBits_le_of_ranks ha co)
    apply max_le_max hP
    rw [hLen,packBinaryMatrix_length]
    apply (Nat.add_le_add_right (Nat.add_le_add_left hdP _) _).trans ?_
    unfold packedMatrixMultiplyPeakBound packedMatrixEntryPeakBound matrixTapePayload serialMatrixEntryPayload
    gcongr

theorem PackedTerminalModel.evaluate_spec {n r w K p : ℕ} {chain : PrefixChain n r}
    {a : BinaryPrefixArchive w n r} (ha : a.Encodes chain) (hb : PrefixMapBounds K p chain) (hK : 0 < K)
    (co : Vector (BinaryFraction w) (2*r)) (order : Equiv.Perm (Fin (n+1))) (x : Cube (Fin (n+1))) :
    let out := (PackedTerminalModel.pack a co).evaluate order x
    out.arithmetic = binaryScoreFromCoefficientsOn order a co x ∧
      out.readBits ≤ packedTerminalReadsBound n K w ∧
      out.writtenBits ≤ packedTerminalWritesBound n K w ∧
      out.peakRegisterBits ≤ packedTerminalPeakBound n K w :=
  evaluate_spec_of_ranks (ha.ranksAtMost hb hK) co order x

end LeanPapers.LowRankCuts
