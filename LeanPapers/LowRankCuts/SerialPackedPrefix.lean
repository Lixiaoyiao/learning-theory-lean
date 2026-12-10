import LeanPapers.LowRankCuts.SerialPackedMatrix
import LeanPapers.LowRankCuts.BinarySpectralArchiveSize

/-! Prefix evaluation using persistent packed matrices and a packed feature row. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

/-- An archive has rank at most `K` at every level, regardless of its
matrix entries. -/
inductive BinaryPrefixArchive.RanksAtMost {w : ℕ} (K : ℕ) :
    {j r : ℕ} → BinaryPrefixArchive w j r → Prop
  | start (hK : 1 ≤ K) : RanksAtMost K .start
  | extend {j r k : ℕ} {prior : BinaryPrefixArchive w j r} {keep : BinaryMatrix (2*r) k w}
      (h : RanksAtMost K prior) (hk : k ≤ K) : RanksAtMost K (.extend prior keep)

theorem BinaryPrefixArchive.RanksAtMost.rank_le {w j r K : ℕ} {a : BinaryPrefixArchive w j r}
    (h : a.RanksAtMost K) : r ≤ K := by
  cases h with
  | start hK => exact hK
  | extend _ hk => exact hk

theorem BinaryPrefixArchive.Encodes.ranksAtMost {w j r K p : ℕ} {chain : PrefixChain j r}
    {a : BinaryPrefixArchive w j r} (ha : a.Encodes chain) (hb : PrefixMapBounds K p chain)
    (hK : 0 < K) : a.RanksAtMost K := by
  induction ha with
  | start => exact .start hK
  | extend _ _ ih =>
    cases hb with
    | extend hprev hk _ _ _ _ => exact .extend (ih hprev) hk

def packedExpansionRead {w r j : ℕ} (row : PackedBinaryMatrix 1 r w)
    (x : Cube (Fin (j+1))) (a : Fin (2*r)) : SerialAccess (BinaryFraction w) :=
  let q := rationalExtensionIndex r a
  let entry := readPackedBinaryMatrix row 0 q.1
  ⟨if q.2 && !x (Fin.last j) then entry.value.negate else entry.value,entry.scanned⟩

theorem packedExpansionRead_spec {w r j : ℕ} (v : Vector (BinaryFraction w) r)
    (x : Cube (Fin (j+1))) (a : Fin (2*r)) :
    let out := packedExpansionRead (packBinaryMatrix (fun _ i => v.get i)) x a
    out.value = binaryCandidateFrom v x a ∧ out.scanned ≤ matrixTapePayload 1 r w := by
  have h := readPackedBinaryMatrix_spec (a := 1) (fun _ i => v.get i) 0 (rationalExtensionIndex r a).1
  dsimp only [packedExpansionRead,binaryCandidateFrom]
  exact ⟨by rw [h.1],h.2⟩

/-- All feature maps stay packed between queries. -/
inductive PackedPrefixArchive (w : ℕ) : ℕ → ℕ → Type
  | start : PackedPrefixArchive w 0 1
  | extend {j r k : ℕ} (prior : PackedPrefixArchive w j r)
      (keep : PackedBinaryMatrix (2*r) k w) : PackedPrefixArchive w (j+1) k

def PackedPrefixArchive.pack {w : ℕ} : {j r : ℕ} → BinaryPrefixArchive w j r → PackedPrefixArchive w j r
  | _, _, .start => .start
  | _, _, .extend prior keep => .extend (pack prior) (packBinaryMatrix keep)

def PackedPrefixArchive.payloadBits {w : ℕ} : {j r : ℕ} → PackedPrefixArchive w j r → ℕ
  | _, _, .start => 0
  | _, _, .extend prior keep => prior.payloadBits + keep.bits.length

theorem PackedPrefixArchive.pack_payloadBits {w j r : ℕ} (a : BinaryPrefixArchive w j r) :
    (PackedPrefixArchive.pack a).payloadBits = a.fractionCount*registerCellWidth w := by
  induction a with
  | start => simp [PackedPrefixArchive.pack,PackedPrefixArchive.payloadBits,BinaryPrefixArchive.fractionCount]
  | extend prior keep ih =>
    simp only [PackedPrefixArchive.pack,PackedPrefixArchive.payloadBits,ih,packBinaryMatrix_length,
      matrixTapePayload,BinaryPrefixArchive.fractionCount,Nat.add_mul]

theorem PackedPrefixArchive.pack_payloadBits_le_of_ranks {w j r K : ℕ}
    {a : BinaryPrefixArchive w j r} (ha : a.RanksAtMost K) :
    (PackedPrefixArchive.pack a).payloadBits ≤ j*matrixTapePayload (2*K) K w := by
  induction ha with
  | start => simp [PackedPrefixArchive.pack,PackedPrefixArchive.payloadBits]
  | @extend j r k prev keep hp hk ih =>
    have hr := hp.rank_le
    simp only [PackedPrefixArchive.pack,PackedPrefixArchive.payloadBits,packBinaryMatrix_length,
      Nat.succ_mul j (matrixTapePayload (2*K) K w)]
    apply Nat.add_le_add ih
    unfold matrixTapePayload
    gcongr

theorem PackedPrefixArchive.pack_payloadBits_le {w j r K p : ℕ} {chain : PrefixChain j r}
    {a : BinaryPrefixArchive w j r} (ha : a.Encodes chain) (hb : PrefixMapBounds K p chain) (hK : 0 < K) :
    (PackedPrefixArchive.pack a).payloadBits ≤ j*matrixTapePayload (2*K) K w :=
  pack_payloadBits_le_of_ranks (ha.ranksAtMost hb hK)

/-- Evaluate the prefix by reading candidates from the preceding packed row
and materializing the next packed row. Tracker includes output assembly and
staged feature values in the transient numeric payload. -/
def PackedPrefixArchive.evaluate {w : ℕ} : {j r : ℕ} → PackedPrefixArchive w j r →
    Cube (Fin j) → SerialKernelWork (PackedBinaryMatrix 1 r w)
  | _, _, .start, _ =>
    let row : PackedBinaryMatrix 1 1 w := packBinaryMatrix (fun _ _ => BinaryFraction.encodeRat w 1)
    ⟨⟨row,0⟩,0,row.bits.length,row.bits.length⟩
  | _, _, .extend (r := r) prior keep, x =>
    let prev := prior.evaluate (fun l => x l.castSucc)
    let source := prev.arithmetic.value
    let entries := Vector.ofFn (fun a => packedExpansionRead source x a)
    let row : PackedBinaryMatrix 1 (2*r) w := packBinaryMatrix (fun _ a => (entries.get a).value)
    let product := packedMatrixMultiply row keep
    ⟨⟨product.arithmetic.value,prev.arithmetic.gates+2*r+product.arithmetic.gates⟩,
      prev.readBits+(∑ a, (entries.get a).scanned)+product.readBits,
      prev.writtenBits+row.bits.length+product.writtenBits,
      max prev.peakRegisterBits (source.bits.length+2*row.bits.length+product.peakRegisterBits)⟩

def packedPrefixLevelReads (K w : ℕ) : ℕ :=
  (2*K)*matrixTapePayload 1 K w + K*packedMatrixEntryReadBound 1 (2*K) K w

def packedPrefixLevelWrites (K w : ℕ) : ℕ :=
  matrixTapePayload 1 (2*K) w + K*(serialMatrixEntryPayload (2*K) w+registerCellWidth w)

def packedPrefixLevelPeak (K w : ℕ) : ℕ :=
  matrixTapePayload 1 K w+2*matrixTapePayload 1 (2*K) w+packedMatrixMultiplyPeakBound 1 (2*K) K w

private theorem packedPrefixReads_mono {K r k w : ℕ} (hr : r ≤ K) (hk : k ≤ K) :
    (2*r)*matrixTapePayload 1 r w + k*packedMatrixEntryReadBound 1 (2*r) k w ≤ packedPrefixLevelReads K w := by
  unfold packedPrefixLevelReads packedMatrixEntryReadBound matrixTapePayload serialMatrixEntryReads serialMatrixEntryPayload
  gcongr

private theorem packedPrefixWrites_mono {K r k w : ℕ} (hr : r ≤ K) (hk : k ≤ K) :
    matrixTapePayload 1 (2*r) w + k*(serialMatrixEntryPayload (2*r) w+registerCellWidth w) ≤ packedPrefixLevelWrites K w := by
  unfold packedPrefixLevelWrites matrixTapePayload serialMatrixEntryPayload
  gcongr

private theorem packedPrefixPeak_mono {K r k w : ℕ} (hr : r ≤ K) (hk : k ≤ K) :
    matrixTapePayload 1 r w+2*matrixTapePayload 1 (2*r) w+packedMatrixMultiplyPeakBound 1 (2*r) k w ≤
      packedPrefixLevelPeak K w := by
  unfold packedPrefixLevelPeak packedMatrixMultiplyPeakBound packedMatrixEntryPeakBound matrixTapePayload serialMatrixEntryPayload
  gcongr

private theorem vectorGetPrefix {l : ℕ} {T : Type*} (f : Fin l → T) (i : Fin l) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

/-- Packed execution agrees with the existing exact binary evaluator and
has explicit bounds on the scalar payload and actual sequential traffic. -/
theorem PackedPrefixArchive.evaluate_spec_of_ranks {w j r K : ℕ}
    {a : BinaryPrefixArchive w j r} (ha : a.RanksAtMost K)
    (x : Cube (Fin j)) :
    let out := (PackedPrefixArchive.pack a).evaluate x
    out.arithmetic.value = packBinaryMatrix (fun _ i => ((a.evaluate x).value.get i)) ∧
      out.arithmetic.gates = (a.evaluate x).gates ∧
      out.readBits ≤ j*packedPrefixLevelReads K w ∧
      out.writtenBits ≤ matrixTapePayload 1 1 w+j*packedPrefixLevelWrites K w ∧
      out.peakRegisterBits ≤ matrixTapePayload 1 1 w+packedPrefixLevelPeak K w := by
  induction ha with
  | start =>
    simp only [PackedPrefixArchive.pack,PackedPrefixArchive.evaluate,BinaryPrefixArchive.evaluate,
      vectorGetPrefix,packBinaryMatrix_length,zero_mul,add_zero,true_and,le_refl]
    exact Nat.le_add_right _ _
  | @extend j r k prev keep hp hk ih =>
      have hr := hp.rank_le
      let v := prev.evaluate (fun l => x l.castSucc)
      let prior := (PackedPrefixArchive.pack prev).evaluate (fun l => x l.castSucc)
      obtain ⟨hv,hg,hread,hwrite,hpeak⟩ := ih (fun l => x l.castSucc)
      change prior.arithmetic.value = packBinaryMatrix (fun _ i => v.value.get i) at hv
      let entries := Vector.ofFn (fun a => packedExpansionRead prior.arithmetic.value x a)
      let row : BinaryMatrix 1 (2*r) w := fun _ a => (entries.get a).value
      have hEntry (i : Fin (2*r)) : (entries.get i).value = binaryCandidateFrom v.value x i ∧
          (entries.get i).scanned ≤ matrixTapePayload 1 r w := by
        unfold entries
        rw [vectorGetPrefix,hv]
        exact packedExpansionRead_spec v.value x i
      have hRow : row = fun _ i => binaryCandidateFrom v.value x i := by
        funext u i
        exact (hEntry i).1
      have hSum : (∑ a, (entries.get a).scanned) ≤ (2*r)*matrixTapePayload 1 r w := by
        exact (Finset.sum_le_sum (fun a _ => (hEntry a).2)).trans_eq (by simp)
      obtain ⟨hpv,hpg,hpr,hpw,hpp⟩ := packedMatrixMultiply_spec row keep
      have hSource : prior.arithmetic.value.bits.length = matrixTapePayload 1 r w := by rw [hv,packBinaryMatrix_length]
      change prior.arithmetic.gates = v.gates at hg
      change prior.readBits ≤ _ at hread
      change prior.writtenBits ≤ _ at hwrite
      change prior.peakRegisterBits ≤ _ at hpeak
      simp only [PackedPrefixArchive.pack,PackedPrefixArchive.evaluate,BinaryPrefixArchive.evaluate]
      change (packedMatrixMultiply (packBinaryMatrix row) (packBinaryMatrix keep)).arithmetic.value = _ ∧
        prior.arithmetic.gates+2*r+(packedMatrixMultiply (packBinaryMatrix row) (packBinaryMatrix keep)).arithmetic.gates = _ ∧
        prior.readBits+(∑ a, (entries.get a).scanned)+(packedMatrixMultiply (packBinaryMatrix row) (packBinaryMatrix keep)).readBits ≤ _ ∧
        prior.writtenBits+(packBinaryMatrix row).bits.length+(packedMatrixMultiply (packBinaryMatrix row) (packBinaryMatrix keep)).writtenBits ≤ _ ∧
        max prior.peakRegisterBits (prior.arithmetic.value.bits.length+2*(packBinaryMatrix row).bits.length+
          (packedMatrixMultiply (packBinaryMatrix row) (packBinaryMatrix keep)).peakRegisterBits) ≤ _
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [hpv,hRow]
        congr 1
        funext u i
        have hu : u = 0 := Subsingleton.elim _ _
        subst u
        rw [vectorGetPrefix]
      · rw [hg,hpg,hRow]
      · rw [Nat.succ_mul j (packedPrefixLevelReads K w)]
        exact (Nat.add_le_add (Nat.add_le_add hread hSum) (by simpa only [one_mul] using hpr)).trans
          (by rw [add_assoc]; exact Nat.add_le_add_left (packedPrefixReads_mono hr hk) _)
      · rw [packBinaryMatrix_length,Nat.succ_mul j (packedPrefixLevelWrites K w)]
        exact (Nat.add_le_add (Nat.add_le_add hwrite le_rfl) (by simpa only [one_mul] using hpw)).trans
          (by simpa only [Nat.add_assoc] using (Nat.add_le_add_left (packedPrefixWrites_mono (w := w) hr hk)
            (matrixTapePayload 1 1 w+j*packedPrefixLevelWrites K w)))
      · rw [hSource,packBinaryMatrix_length]
        exact max_le hpeak ((Nat.add_le_add_left hpp _).trans
          ((packedPrefixPeak_mono hr hk).trans (Nat.le_add_left _ _)))

theorem PackedPrefixArchive.evaluate_spec {w j r K p : ℕ} {chain : PrefixChain j r}
    {a : BinaryPrefixArchive w j r} (ha : a.Encodes chain) (hb : PrefixMapBounds K p chain) (hK : 0 < K)
    (x : Cube (Fin j)) :
    let out := (PackedPrefixArchive.pack a).evaluate x
    out.arithmetic.value = packBinaryMatrix (fun _ i => ((a.evaluate x).value.get i)) ∧
      out.arithmetic.gates = (a.evaluate x).gates ∧
      out.readBits ≤ j*packedPrefixLevelReads K w ∧
      out.writtenBits ≤ matrixTapePayload 1 1 w+j*packedPrefixLevelWrites K w ∧
      out.peakRegisterBits ≤ matrixTapePayload 1 1 w+packedPrefixLevelPeak K w :=
  evaluate_spec_of_ranks (ha.ranksAtMost hb hK) x

end LeanPapers.LowRankCuts
