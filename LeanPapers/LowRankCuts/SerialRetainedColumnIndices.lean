import LeanPapers.LowRankCuts.SerialPackedJacobiRetention

/-! Serial storage of the actual sorted Jacobi column indices. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def packColumnIndices {m : ℕ} (order : List (Fin m)) : List Bool :=
  order.flatMap fun i => encodeRegisterWord (unsignedBits m) (binaryEncode (unsignedBits m) i.val)

theorem packColumnIndices_length {m : ℕ} (order : List (Fin m)) :
    (packColumnIndices order).length = order.length*unsignedBits m := by
  induction order with
  | nil => simp [packColumnIndices]
  | cons i order ih =>
    change (encodeRegisterWord (unsignedBits m) (binaryEncode (unsignedBits m) i.val) ++
      packColumnIndices order).length = _
    rw [List.length_append,encodeRegisterWord_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- A forward scan over fixed-width index words. A truncated word or an
out-of-range decoded index yields none. -/
def serialColumnIndex (m : ℕ) : ℕ → List Bool → SerialAccess (Option (Fin m))
  | 0, bits =>
    let word := serialReadRegisterWord (unsignedBits m) bits
    let idx := word.value.bind (fun p =>
      let v := binaryValue (unsignedBits m) p.1
      if h : v < m then some ⟨v,h⟩ else none)
    ⟨idx,word.scanned⟩
  | j+1, bits =>
    let word := serialReadRegisterWord (unsignedBits m) bits
    match word.value with
    | none => ⟨none,word.scanned⟩
    | some (_,rest) =>
      let out := serialColumnIndex m j rest
      ⟨out.value,word.scanned+out.scanned⟩

private theorem serialReadRegisterWord_nil_of_pos (w : ℕ) (hw : 0 < w) :
    serialReadRegisterWord w [] = ⟨none,0⟩ := by
  cases w with
  | zero => omega
  | succ w => rfl

theorem serialColumnIndex_spec {m : ℕ} (order : List (Fin m)) (j : ℕ) :
    let out := serialColumnIndex m j (packColumnIndices order)
    out.value = order[j]? ∧ out.scanned ≤ (packColumnIndices order).length := by
  have hw : 0 < unsignedBits m := by unfold unsignedBits; omega
  induction j generalizing order with
  | zero =>
    cases order with
    | nil => simp [serialColumnIndex,packColumnIndices,serialReadRegisterWord_nil_of_pos _ hw]
    | cons i order =>
      have h := serialReadRegisterWord_encode (unsignedBits m)
        (binaryEncode (unsignedBits m) i.val) (packColumnIndices order)
      change serialReadRegisterWord (unsignedBits m) (packColumnIndices (i::order)) = _ at h
      have hi : binaryValue (unsignedBits m) (binaryEncode (unsignedBits m) i.val) = i.val :=
        binaryEncode_value _ _ (i.isLt.trans (unsignedBits_spec m))
      simp only [serialColumnIndex,h,Option.bind_some,hi,dif_pos i.isLt,List.getElem?_cons_zero,
        packColumnIndices_length,List.length_cons,Nat.succ_mul]
      exact ⟨True.intro,Nat.le_add_left _ _⟩
  | succ j ih =>
    cases order with
    | nil => simp [serialColumnIndex,packColumnIndices,serialReadRegisterWord_nil_of_pos _ hw]
    | cons i order =>
      have h := serialReadRegisterWord_encode (unsignedBits m)
        (binaryEncode (unsignedBits m) i.val) (packColumnIndices order)
      change serialReadRegisterWord (unsignedBits m) (packColumnIndices (i::order)) = _ at h
      obtain ⟨hv,hr⟩ := ih order
      simp only [serialColumnIndex,h,List.getElem?_cons_succ,packColumnIndices_length,List.length_cons,
        Nat.succ_mul]
      rw [packColumnIndices_length] at hr
      exact ⟨hv,(Nat.add_le_add_left hr _).trans_eq (Nat.add_comm ..)⟩

/-- Read each selected column index once from the sorted tape and reuse it
across all matrix rows. Decoded indices have one presence bit each. -/
def serialRetainedFromOrder {m w : ℕ} (U : BinaryMatrix m m w) (K : ℕ) (order : List (Fin m)) :
    SerialKernelWork (BinaryMatrix m (min m K) w) :=
  let tape := packColumnIndices order
  let selected := Vector.ofFn (fun j : Fin (min m K) => serialColumnIndex m j.val tape)
  let coeff i j := ((selected.get j).value.map (U i)).getD (binaryFractionZero w)
  let stored := tape.length+min m K*(unsignedBits m+1)
  ⟨⟨coeff,0⟩,∑ j, (selected.get j).scanned,stored,stored⟩

theorem serialRetainedFromOrder_spec {m w : ℕ} (U : BinaryMatrix m m w) (K : ℕ) (order : List (Fin m)) :
    let out := serialRetainedFromOrder U K order
    out.arithmetic.value = (fun i (j : Fin (min m K)) => (order[j.val]?.map (U i)).getD (binaryFractionZero w)) ∧
    out.arithmetic.gates = 0 ∧
    out.readBits ≤ min m K*(order.length*unsignedBits m) ∧
    out.writtenBits = order.length*unsignedBits m+min m K*(unsignedBits m+1) ∧
    out.peakRegisterBits = order.length*unsignedBits m+min m K*(unsignedBits m+1) := by
  have hGet (j : Fin (min m K)) :
      (Vector.ofFn (fun k : Fin (min m K) => serialColumnIndex m k.val (packColumnIndices order))).get j =
        serialColumnIndex m j.val (packColumnIndices order) := Vector.getElem_ofFn j.isLt
  simp only [serialRetainedFromOrder,hGet,packColumnIndices_length]
  refine ⟨?_,True.intro,?_,True.intro,True.intro⟩
  · funext i j
    rw [(serialColumnIndex_spec order j.val).1]
  · calc
      _ ≤ ∑ _j : Fin (min m K), order.length*unsignedBits m :=
        Finset.sum_le_sum (fun j _ => by simpa only [packColumnIndices_length] using
          (serialColumnIndex_spec order j.val).2)
      _ = _ := by simp

/-- The exact post-Jacobi order and selected-column arithmetic, with
explicit serial addressing and payload for the resulting index list. -/
def serialOrderedRetainedColumns {m w : ℕ} (B U : BinaryMatrix m m w) (K : ℕ) :
    SerialKernelWork (BinaryMatrix m (min m K) w) :=
  let sorted := binaryColumnOrder B
  let select := serialRetainedFromOrder U K sorted.value
  ⟨⟨select.arithmetic.value,sorted.gates⟩,select.readBits,select.writtenBits,select.peakRegisterBits⟩

theorem serialOrderedRetainedColumns_spec {m w : ℕ} (B U : BinaryMatrix m m w) (K : ℕ) :
    let sorted := binaryColumnOrder B
    let out := serialOrderedRetainedColumns B U K
    out.arithmetic.value = (fun i (j : Fin (min m K)) =>
      (sorted.value[j.val]?.map (U i)).getD (binaryFractionZero w)) ∧
      out.arithmetic.gates = sorted.gates ∧
      out.readBits ≤ min m K*(m*unsignedBits m) ∧
      out.writtenBits = m*unsignedBits m+min m K*(unsignedBits m+1) ∧
      out.peakRegisterBits = m*unsignedBits m+min m K*(unsignedBits m+1) := by
  have hLen : (binaryColumnOrder B).value.length = m := by
    change (workMergeSort (fun i j : Fin m => !(binaryFractionLt (B i i) (B j j)).value)
      (List.finRange m)).value.length = m
    rw [(workMergeSort_spec _ _).1,List.length_mergeSort,List.length_finRange]
  obtain ⟨hv,_,hr,hw,hp⟩ := serialRetainedFromOrder_spec U K (binaryColumnOrder B).value
  rw [hLen] at hr hw hp
  exact ⟨hv,rfl,hr,hw,hp⟩

end LeanPapers.LowRankCuts
