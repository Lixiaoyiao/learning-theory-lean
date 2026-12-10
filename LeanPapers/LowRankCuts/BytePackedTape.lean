import LeanPapers.LowRankCuts.SerialRegisterStore
import Init.Data.ByteArray.Lemmas
import Init.Data.Nat.Bitwise.Lemmas

/-! A native byte tape storing eight logical Boolean cells in each UInt8. -/

namespace LeanPapers.LowRankCuts

def tapeByteCount (bits : ℕ) : ℕ := (bits+7)/8

theorem tapeByteCount_mono : Monotone tapeByteCount := by
  intro n m h
  unfold tapeByteCount
  omega

/-- The byte count is the least whole-byte payload that can hold the bits. -/
theorem tapeByteCount_le_iff (bits bytes : ℕ) : tapeByteCount bits ≤ bytes ↔ bits ≤ 8*bytes := by
  unfold tapeByteCount
  omega

private def paddedTapeWord : (n : ℕ) → List Bool → BinaryWord n
  | 0,_ => ()
  | n+1,bits => (bits.headD false,paddedTapeWord n bits.tail)

private theorem paddedTapeWord_testBit (n : ℕ) (bits : List Bool) {p : ℕ} (hp : p < n) :
    (binaryValue n (paddedTapeWord n bits)).testBit p = bits[p]?.getD false := by
  induction n generalizing p bits with
  | zero => omega
  | succ n ih =>
    cases p with
    | zero =>
      change (binaryBit (bits.headD false)+2*binaryValue n (paddedTapeWord n bits.tail)).testBit 0 = _
      rw [Nat.testBit_zero]
      cases bits with
      | nil => simp [binaryBit]
      | cons b rest => cases b <;> simp [binaryBit,Nat.add_mod]
    | succ p =>
      let low := bits.headD false
      let high := binaryValue n (paddedTapeWord n bits.tail)
      have hLow : binaryBit low < 2 := by cases low <;> decide
      change (binaryBit low+2*high).testBit (p+1) = _
      rw [Nat.testBit_succ,show (binaryBit low+2*high)/2 = high by omega]
      change (binaryValue n (paddedTapeWord n bits.tail)).testBit p = _
      rw [ih bits.tail (by omega)]
      cases bits <;> rfl

private def makeTapeByte (bits : List Bool) : UInt8 := UInt8.ofNat (binaryValue 8 (paddedTapeWord 8 bits))

private theorem makeTapeByte_testBit (bits : List Bool) {p : ℕ} (hp : p < 8) :
    (makeTapeByte bits).toNat.testBit p = bits[p]?.getD false := by
  have hv : binaryValue 8 (paddedTapeWord 8 bits) < 2^8 := binaryValue_lt _ _
  rw [makeTapeByte,UInt8.toNat_ofNat',Nat.mod_eq_of_lt hv]
  exact paddedTapeWord_testBit 8 bits hp

private def tapeBytes : ℕ → List Bool → List UInt8
  | 0,_ => []
  | k+1,bits => makeTapeByte bits :: tapeBytes k (bits.drop 8)

@[simp] private theorem tapeBytes_length (n : ℕ) (bits : List Bool) : (tapeBytes n bits).length = n := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih => simp only [tapeBytes,List.length_cons,ih]

private theorem tapeBytes_getElem (n : ℕ) (bits : List Bool) {j : ℕ} (hj : j < n) :
    (tapeBytes n bits)[j]'(by simpa only [tapeBytes_length] using hj) = makeTapeByte (bits.drop (8*j)) := by
  induction j generalizing n bits with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [tapeBytes]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      change (tapeBytes n (bits.drop 8))[j]'(by simp only [tapeBytes_length]; omega) = _
      rw [ih n (bits.drop 8) (by omega),List.drop_drop]
      congr 2
      omega

/-- A packed byte array and the number of meaningful bits. Its final byte
may contain padding. The proof concerns the UInt8 payload length. -/
structure BytePackedTape where
  bytes : ByteArray
  bitLength : ℕ
  byteCount : bytes.size = tapeByteCount bitLength

def BytePackedTape.pack (bits : List Bool) : BytePackedTape :=
  ⟨(tapeBytes (tapeByteCount bits.length) bits).toByteArray,bits.length,
    by simp only [List.size_toByteArray,tapeBytes_length]⟩

theorem BytePackedTape.pack_size (bits : List Bool) :
    (BytePackedTape.pack bits).bytes.size = tapeByteCount bits.length :=
  (BytePackedTape.pack bits).byteCount

/-- Validate a resident byte buffer supplied by a caller. -/
def BytePackedTape.checked (bytes : ByteArray) (bits : ℕ) : Option BytePackedTape :=
  if h : bytes.size = tapeByteCount bits then some ⟨bytes,bits,h⟩ else none

theorem BytePackedTape.checked_pack (bits : List Bool) :
    BytePackedTape.checked (BytePackedTape.pack bits).bytes bits.length =
      some (BytePackedTape.pack bits) := by
  rw [BytePackedTape.checked,dif_pos (BytePackedTape.pack_size bits)]
  rfl

theorem BytePackedTape.byteIndex_lt (tape : BytePackedTape) {bit : ℕ} (h : bit < tape.bitLength) :
    bit/8 < tape.bytes.size := by
  rw [tape.byteCount,tapeByteCount]
  omega

/-- Only the indexed native byte is loaded. Padding bits are unavailable. -/
def BytePackedTape.getBit (tape : BytePackedTape) (bit : ℕ) : Option Bool :=
  if h : bit < tape.bitLength then
    some ((tape.bytes[bit/8]'(tape.byteIndex_lt h)).toNat.testBit (bit%8))
  else none

theorem BytePackedTape.getBit_pack (bits : List Bool) (i : ℕ) :
    (BytePackedTape.pack bits).getBit i = bits[i]? := by
  by_cases hi : i < bits.length
  · have hb : i/8 < tapeByteCount bits.length := by unfold tapeByteCount; omega
    have hm : i%8 < 8 := Nat.mod_lt _ (by decide)
    have hi' : i < (BytePackedTape.pack bits).bitLength := hi
    unfold BytePackedTape.getBit
    rw [dif_pos hi']
    change some (((tapeBytes (tapeByteCount bits.length) bits).toByteArray[i/8]'(by
      simp only [List.size_toByteArray,tapeBytes_length]; exact hb)).toNat.testBit (i%8)) = _
    rw [List.getElem_toByteArray,tapeBytes_getElem _ _ hb,makeTapeByte_testBit _ hm,List.getElem?_drop]
    rw [show 8*(i/8)+i%8 = i by omega,List.getElem?_eq_getElem hi,Option.getD_some]
  · have hi' : ¬i < (BytePackedTape.pack bits).bitLength := hi
    unfold BytePackedTape.getBit
    rw [dif_neg hi',List.getElem?_eq_none (Nat.le_of_not_gt hi)]

/-- Decode a contiguous segment from the checked bit cursor. Only this
segment is materialized, leaving later bytes resident in the original array. -/
def BytePackedTape.read (tape : BytePackedTape) :
    (n cursor : ℕ) → SerialAccess (Option (List Bool × ℕ))
  | 0,p => ⟨some ([],p),0⟩
  | n+1,p =>
    match tape.getBit p with
    | none => ⟨none,0⟩
    | some b =>
      let rest := tape.read n (p+1)
      ⟨rest.value.map (fun (bits,endAt) => (b::bits,endAt)),1+rest.scanned⟩

/-- The reader consumes exactly the requested segment. The cursor can start
inside a byte, so adjacent records need no alignment padding. -/
theorem BytePackedTape.read_pack_segment (pre segment suffix : List Bool) :
    (BytePackedTape.pack (pre ++ segment ++ suffix)).read segment.length pre.length =
      ⟨some (segment,pre.length+segment.length),segment.length⟩ := by
  induction segment generalizing pre with
  | nil => simp [BytePackedTape.read]
  | cons b rest ih =>
    have hFirst : (BytePackedTape.pack (pre ++ (b::rest) ++ suffix)).getBit pre.length = some b := by
      rw [BytePackedTape.getBit_pack,List.append_assoc]
      simp
    have hTape : ((pre ++ [b]) ++ rest ++ suffix) = pre ++ (b::rest) ++ suffix := by
      simp only [List.append_assoc,List.singleton_append]
    have hNext := ih (pre ++ [b])
    rw [hTape,List.length_append,List.length_singleton] at hNext
    simp only [BytePackedTape.read,List.length_cons,hFirst,hNext,Option.map_some]
    simp [Nat.add_comm,Nat.add_left_comm]

private def BytePackedTape.readLoop (tape : BytePackedTape) :
    ℕ → ℕ → List Bool → ℕ → SerialAccess (Option (List Bool × ℕ))
  | 0,p,rev,scanned => ⟨some (rev.reverse,p),scanned⟩
  | n+1,p,rev,scanned =>
    match tape.getBit p with
    | none => ⟨none,scanned⟩
    | some b => tape.readLoop n (p+1) (b::rev) (scanned+1)

private theorem BytePackedTape.readLoop_eq (tape : BytePackedTape) (n p : ℕ)
    (rev : List Bool) (scanned : ℕ) :
    tape.readLoop n p rev scanned =
      let r := tape.read n p
      ⟨r.value.map (fun (bits,endAt) => (rev.reverse ++ bits,endAt)),scanned+r.scanned⟩ := by
  induction n generalizing p rev scanned with
  | zero => simp [BytePackedTape.readLoop,BytePackedTape.read]
  | succ n ih =>
    cases h : tape.getBit p with
    | none => simp [BytePackedTape.readLoop,BytePackedTape.read,h]
    | some b =>
      simp only [BytePackedTape.readLoop,BytePackedTape.read,h,ih]
      rcases (tape.read n (p+1)).value with _ | ⟨bits,endAt⟩
      · simp [Nat.add_assoc]
      · simp [List.append_assoc,Nat.add_assoc]

/-- Tail-recursive implementation of the checked segment reader. -/
def BytePackedTape.readTail (tape : BytePackedTape) (n p : ℕ) :
    SerialAccess (Option (List Bool × ℕ)) :=
  tape.readLoop n p [] 0

theorem BytePackedTape.readTail_eq (tape : BytePackedTape) (n p : ℕ) :
    tape.readTail n p = tape.read n p := by
  rw [BytePackedTape.readTail,BytePackedTape.readLoop_eq]
  rcases tape.read n p with ⟨_ | ⟨bits,endAt⟩,scanned⟩ <;> simp

/-- Every byte address in a successful logical window lies between its
first and last byte. -/
theorem BytePackedTape.read_window_address (tape : BytePackedTape) {p k i : ℕ}
    (hwin : p+k ≤ tape.bitLength) (hi : i < k) :
    p/8 ≤ (p+i)/8 ∧ (p+i)/8 ≤ (p+k-1)/8 ∧ (p+i)/8 < tape.bytes.size := by
  exact ⟨by omega,by omega,tape.byteIndex_lt (by omega)⟩

end LeanPapers.LowRankCuts
