import LeanPapers.LowRankCuts.ScratchPackedMatrix
import LeanPapers.LowRankCuts.SerialSampleScoreArithmetic
import LeanPapers.LowRankCuts.SerialPackedTerminal

/-! Packed feature and terminal prediction with serial scalar scratch. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

private theorem maxWithScratch {a b x y s : ℕ} (hx : x ≤ a+s) (hy : y ≤ b+s) :
    max x y ≤ max a b+s :=
  max_le (hx.trans (Nat.add_le_add_right (le_max_left _ _) _))
    (hy.trans (Nat.add_le_add_right (le_max_right _ _) _))

def scratchPackedPrefixEvaluate {w : ℕ} : {j r : ℕ} → PackedPrefixArchive w j r →
    Cube (Fin j) → SerialKernelWork (PackedBinaryMatrix 1 r w)
  | _,_,.start,x => (PackedPrefixArchive.start : PackedPrefixArchive w 0 1).evaluate x
  | _,_,.extend (r := r) prior keep,x =>
    let prev := scratchPackedPrefixEvaluate prior (fun l => x l.castSucc)
    let source := prev.arithmetic.value
    let entries := Vector.ofFn (fun a => packedExpansionRead source x a)
    let row : PackedBinaryMatrix 1 (2*r) w := packBinaryMatrix (fun _ a => (entries.get a).value)
    let product := scratchPackedMatrixMultiply row keep
    ⟨⟨product.arithmetic.value,prev.arithmetic.gates+2*r+product.arithmetic.gates⟩,
      prev.readBits+(∑ a, (entries.get a).scanned)+product.readBits,
      prev.writtenBits+row.bits.length+product.writtenBits,
      max prev.peakRegisterBits (source.bits.length+2*row.bits.length+product.peakRegisterBits)⟩

theorem scratchPackedPrefixEvaluate_spec {w j r : ℕ} (p : PackedPrefixArchive w j r) (x : Cube (Fin j)) :
    PackedScratchMatch (scratchPackedPrefixEvaluate p x) (p.evaluate x) (serialRegisterScratchArena w) := by
  induction p with
  | start => exact ⟨rfl,rfl,rfl,Nat.le_add_right _ _⟩
  | @extend j r k prior keep ih =>
    let prev := scratchPackedPrefixEvaluate prior (fun l => x l.castSucc)
    let base := prior.evaluate (fun l => x l.castSucc)
    let row (source : PackedBinaryMatrix 1 r w) : PackedBinaryMatrix 1 (2*r) w :=
      packBinaryMatrix (fun _ a => ((Vector.ofFn (fun a => packedExpansionRead source x a)).get a).value)
    obtain ⟨hp,hr,hw,hb⟩ := ih (fun l => x l.castSucc)
    change prev.arithmetic = base.arithmetic at hp
    change prev.readBits = base.readBits at hr
    change prev.writtenBits = base.writtenBits at hw
    change prev.peakRegisterBits ≤ base.peakRegisterBits+_ at hb
    obtain ⟨hm,hmr,hmw,hmp⟩ := scratchPackedMatrixMultiply_spec (row prev.arithmetic.value) keep
    have hpeak : (scratchPackedMatrixMultiply (row prev.arithmetic.value) keep).peakRegisterBits ≤
        (packedMatrixMultiply (row base.arithmetic.value) keep).peakRegisterBits+serialRegisterScratchArena w := by
      rw [← hp]
      exact hmp
    refine ⟨?_,?_,?_,?_⟩
    · change BinaryWork.mk (scratchPackedMatrixMultiply (row prev.arithmetic.value) keep).arithmetic.value
        (prev.arithmetic.gates+2*r+(scratchPackedMatrixMultiply (row prev.arithmetic.value) keep).arithmetic.gates) = _
      rw [hm,hp]
      rfl
    · change prev.readBits+(∑ a : Fin (2*r), ((Vector.ofFn (fun a => packedExpansionRead prev.arithmetic.value x a)).get a).scanned)+
        (scratchPackedMatrixMultiply (row prev.arithmetic.value) keep).readBits = _
      rw [hr,hmr,hp]
      rfl
    · change prev.writtenBits+(row prev.arithmetic.value).bits.length+
        (scratchPackedMatrixMultiply (row prev.arithmetic.value) keep).writtenBits = _
      rw [hw,hmw,hp]
      rfl
    · change max prev.peakRegisterBits (prev.arithmetic.value.bits.length+2*(row prev.arithmetic.value).bits.length+
        (scratchPackedMatrixMultiply (row prev.arithmetic.value) keep).peakRegisterBits) ≤
        max base.peakRegisterBits (base.arithmetic.value.bits.length+2*(row base.arithmetic.value).bits.length+
          (packedMatrixMultiply (row base.arithmetic.value) keep).peakRegisterBits)+serialRegisterScratchArena w
      apply maxWithScratch hb
      have hz : prev.arithmetic.value.bits.length+2*(row prev.arithmetic.value).bits.length =
          base.arithmetic.value.bits.length+2*(row base.arithmetic.value).bits.length := by rw [hp]
      rw [hz]
      exact (Nat.add_le_add_left hpeak _).trans_eq (by ring)

/-- Execute the stored feature archive and terminal contraction with one
scalar replay arena, and execute division and clipping with scratch tapes. -/
def scratchPackedTerminalEvaluate {n r w : ℕ} (model : PackedTerminalModel n r w)
    (order : Equiv.Perm (Fin (n+1))) (x : Cube (Fin (n+1))) : SerialKernelWork (BinaryFraction w) :=
  let y := (fullPrefixEquiv order).symm x
  let prev := scratchPackedPrefixEvaluate model.archive (fun i => y i.castSucc)
  let entries := Vector.ofFn (fun i => packedExpansionRead prev.arithmetic.value y i)
  let col : PackedBinaryMatrix (2*r) 1 w := packBinaryMatrix (fun i _ => (entries.get i).value)
  let dot := scratchPackedMatrixMultiply model.coeff col
  let scalar := readPackedBinaryMatrix dot.arithmetic.value 0 0
  let half := scratchCheckedOperation .div scalar.value (BinaryFraction.encodeRat w 2)
  let out := scratchClip half.arithmetic.value
  ⟨⟨out.arithmetic.value,prev.arithmetic.gates+2*r+dot.arithmetic.gates+half.arithmetic.gates+out.arithmetic.gates⟩,
    prev.readBits+(∑ i, (entries.get i).scanned)+dot.readBits+scalar.scanned,
    prev.writtenBits+col.bits.length+dot.writtenBits,
    model.payloadBits+max prev.peakRegisterBits (prev.arithmetic.value.bits.length+2*col.bits.length+
      dot.peakRegisterBits+4*registerCellWidth w+max half.peakBits out.peakBits)⟩

def scratchPackedTerminalExtraBits (w : ℕ) : ℕ :=
  serialRegisterScratchArena w+max (scratchCheckedOperationPeak w) (scratchClipPeak w)

theorem scratchPackedTerminalEvaluate_spec {n r w : ℕ} (model : PackedTerminalModel n r w)
    (order : Equiv.Perm (Fin (n+1))) (x : Cube (Fin (n+1))) :
    PackedScratchMatch (scratchPackedTerminalEvaluate model order x) (model.evaluate order x)
      (scratchPackedTerminalExtraBits w) := by
  let y := (fullPrefixEquiv order).symm x
  let prev := scratchPackedPrefixEvaluate model.archive (fun i => y i.castSucc)
  let base := model.archive.evaluate (fun i => y i.castSucc)
  let col (row : PackedBinaryMatrix 1 r w) : PackedBinaryMatrix (2*r) 1 w :=
    packBinaryMatrix (fun i _ => ((Vector.ofFn (fun i => packedExpansionRead row y i)).get i).value)
  let dot := scratchPackedMatrixMultiply model.coeff (col prev.arithmetic.value)
  let old := packedMatrixMultiply model.coeff (col base.arithmetic.value)
  let scalar := readPackedBinaryMatrix dot.arithmetic.value 0 0
  let half := scratchCheckedOperation .div scalar.value (BinaryFraction.encodeRat w 2)
  let out := scratchClip half.arithmetic.value
  obtain ⟨hP,hR,hW,hB⟩ := scratchPackedPrefixEvaluate_spec model.archive (fun i => y i.castSucc)
  change prev.arithmetic = base.arithmetic at hP
  change prev.readBits = base.readBits at hR
  change prev.writtenBits = base.writtenBits at hW
  change prev.peakRegisterBits ≤ base.peakRegisterBits+_ at hB
  have hm : PackedScratchMatch dot old (serialRegisterScratchArena w) := by
    change PackedScratchMatch (scratchPackedMatrixMultiply model.coeff (col prev.arithmetic.value)) old _
    rw [hP]
    exact scratchPackedMatrixMultiply_spec _ _
  obtain ⟨hM,hMR,hMW,hMP⟩ := hm
  obtain ⟨hH,hHP⟩ := scratchCheckedOperation_spec .div scalar.value (BinaryFraction.encodeRat w 2)
  obtain ⟨hC,hCP⟩ := scratchClip_spec half.arithmetic.value
  change half.arithmetic = _ at hH
  change out.arithmetic = _ at hC
  change half.peakBits ≤ _ at hHP
  change out.peakBits ≤ _ at hCP
  refine ⟨?_,?_,?_,?_⟩
  · change BinaryWork.mk out.arithmetic.value
      (prev.arithmetic.gates+2*r+dot.arithmetic.gates+half.arithmetic.gates+out.arithmetic.gates) = _
    rw [hC,hH,hP]
    simp only [scalar,hM]
    rfl
  · change prev.readBits+(∑ i : Fin (2*r), ((Vector.ofFn (fun i => packedExpansionRead prev.arithmetic.value y i)).get i).scanned)
      +dot.readBits+scalar.scanned = _
    rw [hR,hP,hMR]
    simp only [scalar,hM]
    rfl
  · change prev.writtenBits+(col prev.arithmetic.value).bits.length+dot.writtenBits = _
    rw [hW,hP,hMW]
    rfl
  · let held := base.arithmetic.value.bits.length+2*(col base.arithmetic.value).bits.length
    have hz : prev.arithmetic.value.bits.length+2*(col prev.arithmetic.value).bits.length = held := by rw [hP]
    have hScalar := max_le_max hHP hCP
    change model.payloadBits+max prev.peakRegisterBits
      (prev.arithmetic.value.bits.length+2*(col prev.arithmetic.value).bits.length+dot.peakRegisterBits+
        4*registerCellWidth w+max half.peakBits out.peakBits) ≤
      model.payloadBits+max base.peakRegisterBits (held+old.peakRegisterBits+4*registerCellWidth w)+
        scratchPackedTerminalExtraBits w
    rw [hz,Nat.add_assoc model.payloadBits]
    apply Nat.add_le_add_left
    apply maxWithScratch
    · exact hB.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    · unfold scratchPackedTerminalExtraBits
      omega

end LeanPapers.LowRankCuts
