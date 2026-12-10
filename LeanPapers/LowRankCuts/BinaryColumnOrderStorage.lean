import LeanPapers.LowRankCuts.MergeSortIndexStorage

/-! Apply the storage-accounted stable sort to actual fixed-width column
index words and use the serial retained-column selector on its result. -/

namespace LeanPapers.LowRankCuts

private theorem workMerge_mapExact {A B : Type*} (f : A → B) (le : B → B → Bool) :
    ∀ xs ys : List A,
    let out := workMerge (fun a b => le (f a) (f b)) xs ys
    let repr := workMerge le (xs.map f) (ys.map f)
    out.value.map f = repr.value ∧ out.steps = repr.steps
  | [], ys => by simp [workMerge]
  | x::xs, [] => by simp [workMerge]
  | x::xs, y::ys => by
    by_cases h : le (f x) (f y)
    · obtain ⟨hv,hg⟩ := workMerge_mapExact f le xs (y::ys)
      simp only [workMerge,List.map_cons,if_pos h,hv,hg,true_and]
    · obtain ⟨hv,hg⟩ := workMerge_mapExact f le (x::xs) ys
      simp only [workMerge,List.map_cons,if_neg h,hv,hg,true_and]
termination_by xs ys => xs.length+ys.length

open List.MergeSort.Internal in
private theorem workMergeSort_mapExact {A B : Type*} (f : A → B) (le : B → B → Bool) :
    ∀ xs : List A,
    let out := workMergeSort (fun a b => le (f a) (f b)) xs
    let repr := workMergeSort le (xs.map f)
    out.value.map f = repr.value ∧ out.steps = repr.steps
  | [] => by simp [workMergeSort]
  | [a] => by simp [workMergeSort]
  | a::b::xs => by
    let split := splitInTwo ⟨a::b::xs,rfl⟩
    let split' := splitInTwo ⟨f a::f b::xs.map f,rfl⟩
    let L := split.1.val
    let R := split.2.val
    let L' := split'.1.val
    let R' := split'.2.val
    have hLt : L.length < (a::b::xs).length := by
      have h : L.length = ((a::b::xs).length+1)/2 := split.1.2
      simp only [List.length_cons] at *
      omega
    have hRt : R.length < (a::b::xs).length := by
      have h : R.length = (a::b::xs).length/2 := split.2.2
      simp only [List.length_cons] at *
      omega
    have hL : L' = L.map f := by
      simp only [L',L,split,split',splitInTwo_fst,List.length_cons,List.length_map,List.map_take,List.map_cons]
    have hR : R' = R.map f := by
      simp only [R',R,split,split',splitInTwo_snd,List.length_cons,List.length_map,List.map_drop,List.map_cons]
    let cmp := fun a b => le (f a) (f b)
    let left := workMergeSort cmp L
    let right := workMergeSort cmp R
    let left' := workMergeSort le L'
    let right' := workMergeSort le R'
    obtain ⟨hlV,hlG⟩ := workMergeSort_mapExact f le L
    obtain ⟨hrV,hrG⟩ := workMergeSort_mapExact f le R
    have hRleft : left.value.map f = left'.value := by simpa only [left',hL] using hlV
    have hRright : right.value.map f = right'.value := by simpa only [right',hR] using hrV
    have hGleft : left.steps = left'.steps := by simpa only [left',hL] using hlG
    have hGright : right.steps = right'.steps := by simpa only [right',hR] using hrG
    obtain ⟨hv,hg⟩ := workMerge_mapExact f le left.value right.value
    rw [hRleft,hRright] at hv hg
    rw [workMergeSort,List.map_cons,List.map_cons,workMergeSort]
    change (workMerge cmp left.value right.value).value.map f = (workMerge le left'.value right'.value).value ∧
      left.steps+right.steps+(workMerge cmp left.value right.value).steps =
        left'.steps+right'.steps+(workMerge le left'.value right'.value).steps
    exact ⟨hv,by rw [hGleft,hGright,hg]⟩
termination_by xs => xs.length

abbrev SortColumnWord (m : ℕ) :=
  {word : BinaryWord (unsignedBits m) // binaryValue (unsignedBits m) word < m}

def encodeSortColumn {m : ℕ} (i : Fin m) : SortColumnWord m :=
  ⟨binaryEncode (unsignedBits m) i.val,by
    rw [binaryEncode_value _ _ (i.isLt.trans (unsignedBits_spec m))]
    exact i.isLt⟩

def decodeSortColumn {m : ℕ} (i : SortColumnWord m) : Fin m :=
  ⟨binaryValue (unsignedBits m) i.val,i.property⟩

@[simp] theorem decodeSortColumn_encode {m : ℕ} (i : Fin m) :
    decodeSortColumn (encodeSortColumn i) = i := by
  apply Fin.ext
  exact binaryEncode_value _ _ (i.isLt.trans (unsignedBits_spec m))

structure BinaryColumnSortStorage (m : ℕ) where
  arithmetic : BinaryWork (List (Fin m))
  indexReadBits : ℕ
  indexWrittenBits : ℕ
  peakIndexBits : ℕ
  peakFrames : ℕ

/-- Stable sorting on fixed-width column words. The read/write counts
measure index payload. Columns are decoded once more to supply the
original index interface, so that output is included in the bound. -/
def binaryColumnOrderWithStorage {m w : ℕ} (B : BinaryMatrix m m w) : BinaryColumnSortStorage m :=
  let le (i j : Fin m) := !(binaryFractionLt (B i i) (B j j)).value
  let encoded := (List.finRange m).map encodeSortColumn
  let out := mergeSortWithIndexStorage (fun a b => le (decodeSortColumn a) (decodeSortColumn b)) encoded
  let W := unsignedBits m
  ⟨⟨out.result.value.map decodeSortColumn,out.result.steps*(binaryComparisonGateBound w+1)⟩,
    (out.indexReads+m)*W,(m+out.indexWrites+m)*W,(out.peakIndexSlots+m)*W,out.peakFrames⟩

theorem binaryColumnOrderWithStorage_spec {m w : ℕ} (B : BinaryMatrix m m w) :
    let out := binaryColumnOrderWithStorage B
    let W := unsignedBits m
    out.arithmetic = binaryColumnOrder B ∧
      out.indexReadBits ≤ (8*m^2+m)*W ∧ out.indexWrittenBits ≤ (8*m^2+2*m)*W ∧
      out.peakIndexBits ≤ (8*m^2+m)*W ∧ out.peakFrames ≤ 2*m+1 := by
  let le (i j : Fin m) := !(binaryFractionLt (B i i) (B j j)).value
  let encoded := (List.finRange m).map encodeSortColumn
  let cmp := fun a b => le (decodeSortColumn a) (decodeSortColumn b)
  let out := mergeSortWithIndexStorage cmp encoded
  obtain ⟨hWork,hRead,hWrite,hPeak,hFrames⟩ := mergeSortWithIndexStorage_spec cmp encoded
  have hLen : encoded.length = m := by simp [encoded]
  rw [hLen] at hRead hWrite hPeak hFrames
  have he : encoded.map decodeSortColumn = List.finRange m := by
    simp [encoded,List.map_map,Function.comp_def]
  obtain ⟨hv,hg⟩ := workMergeSort_mapExact decodeSortColumn le encoded
  change out.result = workMergeSort cmp encoded at hWork
  rw [← hWork,he] at hv hg
  refine ⟨?_,Nat.mul_le_mul_right _ (Nat.add_le_add_right hRead _),?_,
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hPeak _),hFrames⟩
  · change BinaryWork.mk (out.result.value.map decodeSortColumn)
        (out.result.steps*(binaryComparisonGateBound w+1)) =
      ⟨(workMergeSort le (List.finRange m)).value,(workMergeSort le (List.finRange m)).steps*(binaryComparisonGateBound w+1)⟩
    rw [hv,hg]
  · apply Nat.mul_le_mul_right
    change m+out.indexWrites+m ≤ 8*m^2+2*m
    exact (Nat.add_le_add_right (Nat.add_le_add_left hWrite _) _).trans_eq (by ring)

structure StoredRetainedIndexWork (m w K : ℕ) where
  arithmetic : BinaryWork (BinaryMatrix m (min m K) w)
  indexReadBits : ℕ
  indexWrittenBits : ℕ
  peakIndexBits : ℕ
  peakSortFrames : ℕ

/-- Only index buffers and control frames are profiled here. The input
matrices and arithmetic comparator temporaries have independent costs. -/
def storedRetainedColumnsFromJacobi {m w : ℕ} (B U : BinaryMatrix m m w) (K : ℕ) :
    StoredRetainedIndexWork m w K :=
  let order := binaryColumnOrderWithStorage B
  let select := serialRetainedFromOrder U K order.arithmetic.value
  let retainedOrderBits := order.arithmetic.value.length*unsignedBits m
  ⟨⟨select.arithmetic.value,order.arithmetic.gates⟩,
    order.indexReadBits+select.readBits,order.indexWrittenBits+select.writtenBits,
    max order.peakIndexBits (retainedOrderBits+select.peakRegisterBits),order.peakFrames⟩

theorem storedRetainedColumnsFromJacobi_spec {m w : ℕ} (B U : BinaryMatrix m m w) (K : ℕ) :
    let out := storedRetainedColumnsFromJacobi B U K
    let W := unsignedBits m
    let k := min m K
    out.arithmetic = (serialOrderedRetainedColumns B U K).arithmetic ∧
      out.indexReadBits ≤ (8*m^2+m)*W+k*(m*W) ∧
      out.indexWrittenBits ≤ (8*m^2+2*m)*W+(m*W+k*(W+1)) ∧
      out.peakIndexBits ≤ max ((8*m^2+m)*W) (2*m*W+k*(W+1)) ∧
      out.peakSortFrames ≤ 2*m+1 := by
  let order := binaryColumnOrderWithStorage B
  let select := serialRetainedFromOrder U K order.arithmetic.value
  obtain ⟨hOrder,hR,hW,hP,hF⟩ := binaryColumnOrderWithStorage_spec B
  obtain ⟨_,_,hr,hw,hp⟩ := serialRetainedFromOrder_spec U K order.arithmetic.value
  have hEq : order.arithmetic = binaryColumnOrder B := hOrder
  have hLen : order.arithmetic.value.length = m := by
    rw [hEq]
    change (workMergeSort (fun i j : Fin m => !(binaryFractionLt (B i i) (B j j)).value)
      (List.finRange m)).value.length = m
    rw [(workMergeSort_spec _ _).1,List.length_mergeSort,List.length_finRange]
  rw [hLen] at hr hw hp
  refine ⟨?_,Nat.add_le_add hR hr,Nat.add_le_add hW hw.le,?_,hF⟩
  · simp only [storedRetainedColumnsFromJacobi,serialOrderedRetainedColumns,hOrder]
  · change max order.peakIndexBits (order.arithmetic.value.length*unsignedBits m+select.peakRegisterBits) ≤ _
    rw [hLen,show select.peakRegisterBits = _ from hp]
    exact max_le_max hP (le_of_eq (by ring))

end LeanPapers.LowRankCuts
