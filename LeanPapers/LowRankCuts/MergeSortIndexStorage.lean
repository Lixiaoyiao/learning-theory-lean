import LeanPapers.LowRankCuts.SerialRetainedColumnIndices

/-! Index-slot and frame accounting for the exact stable merge-sort control.
The payload model allows a frame to retain all its input and output lists;
it uses no assumption that the host garbage collector recycles their cells. -/

namespace LeanPapers.LowRankCuts

structure MergeIndexWork (A : Type*) where
  result : RationalWork (List A)
  indexReads : ℕ
  indexWrites : ℕ
  peakIndexSlots : ℕ
  peakFrames : ℕ

private def restoreMergeHead {A : Type*} (x : A) (inputs : ℕ) (tail : MergeIndexWork A) : MergeIndexWork A :=
  ⟨⟨x :: tail.result.value,tail.result.steps+1⟩,2+tail.indexReads,tail.indexWrites+1,
    max (inputs+tail.peakIndexSlots) (inputs+tail.result.value.length+1),tail.peakFrames+1⟩

/-- Each comparison reads two head indices and prepends one result index.
An exhausted side returns the other suffix and writes no index. -/
def mergeWithIndexStorage {A : Type*} (le : A → A → Bool) :
    List A → List A → MergeIndexWork A
  | [], ys => ⟨⟨ys,0⟩,0,0,ys.length,1⟩
  | xs, [] => ⟨⟨xs,0⟩,0,0,xs.length,1⟩
  | x::xs, y::ys =>
    let inputs := (x::xs).length+(y::ys).length
    if le x y then restoreMergeHead x inputs (mergeWithIndexStorage le xs (y::ys))
    else restoreMergeHead y inputs (mergeWithIndexStorage le (x::xs) ys)
termination_by xs ys => xs.length+ys.length

private theorem restore_merge_bounds {A : Type*} (x : A) (n : ℕ) (op : MergeIndexWork A)
    (hLength : op.result.value.length = n)
    (hR : op.indexReads ≤ 2*n) (hW : op.indexWrites ≤ n)
    (hP : op.peakIndexSlots ≤ 2*n^2) (hF : op.peakFrames ≤ n+1) :
    let out := restoreMergeHead x (n+1) op
    out.indexReads ≤ 2*(n+1) ∧ out.indexWrites ≤ n+1 ∧
      out.peakIndexSlots ≤ 2*(n+1)^2 ∧ out.peakFrames ≤ n+1+1 := by
  simp only [restoreMergeHead,hLength]
  refine ⟨by omega,by omega, max_le ?_ ?_,by omega⟩
  · nlinarith only [hP]
  · nlinarith

theorem mergeWithIndexStorage_spec {A : Type*} (le : A → A → Bool) : ∀ xs ys : List A,
    let out := mergeWithIndexStorage le xs ys
    let n := xs.length+ys.length
    out.result = workMerge le xs ys ∧
      out.indexReads ≤ 2*n ∧ out.indexWrites ≤ n ∧
      out.peakIndexSlots ≤ 2*n^2 ∧ out.peakFrames ≤ n+1
  | [], ys => by
    simp only [mergeWithIndexStorage,workMerge,List.length_nil,Nat.zero_add,zero_le,true_and]
    constructor
    · nlinarith [Nat.le_mul_self ys.length]
    · omega
  | x::xs, [] => by
    simp only [mergeWithIndexStorage,workMerge,List.length_nil,Nat.add_zero,zero_le,true_and]
    constructor
    · nlinarith [Nat.le_mul_self (x::xs).length]
    · omega
  | x::xs, y::ys => by
    by_cases h : le x y
    · obtain ⟨he,hR,hW,hP,hF⟩ := mergeWithIndexStorage_spec le xs (y::ys)
      have hLen : (mergeWithIndexStorage le xs (y::ys)).result.value.length = xs.length+(y::ys).length := by
        rw [he,(workMerge_spec le xs (y::ys)).1,List.length_merge]
      have hb := restore_merge_bounds x (xs.length+(y::ys).length)
        (mergeWithIndexStorage le xs (y::ys)) hLen hR hW hP hF
      have hsum : (x::xs).length+(y::ys).length = xs.length+(y::ys).length+1 := by simp; omega
      rw [mergeWithIndexStorage,workMerge,if_pos h,if_pos h,hsum]
      exact ⟨by simp only [restoreMergeHead,he],hb⟩
    · obtain ⟨he,hR,hW,hP,hF⟩ := mergeWithIndexStorage_spec le (x::xs) ys
      have hLen : (mergeWithIndexStorage le (x::xs) ys).result.value.length = (x::xs).length+ys.length := by
        rw [he,(workMerge_spec le (x::xs) ys).1,List.length_merge]
      have hb := restore_merge_bounds y ((x::xs).length+ys.length)
        (mergeWithIndexStorage le (x::xs) ys) hLen hR hW hP hF
      have hsum : (x::xs).length+(y::ys).length = (x::xs).length+ys.length+1 := by simp; omega
      rw [mergeWithIndexStorage,workMerge,if_neg h,if_neg h,hsum]
      exact ⟨by simp only [restoreMergeHead,he],hb⟩
termination_by xs ys => xs.length+ys.length

open List.MergeSort.Internal in
/-- Same stable split and merge order as workMergeSort. The split budget
allows a length pass, two structural passes, and one whole input's worth
of writes. The frame budget keeps every local index buffer live. -/
def mergeSortWithIndexStorage {A : Type*} (le : A → A → Bool) :
    (xs : List A) → MergeIndexWork A
  | [] => ⟨⟨[],0⟩,0,0,0,1⟩
  | [x] => ⟨⟨[x],0⟩,0,0,1,1⟩
  | x::y::xs =>
    let split := splitInTwo ⟨x::y::xs,rfl⟩
    have := by simpa using split.1.2
    have := by simpa using split.2.2
    let left := mergeSortWithIndexStorage le split.1
    let right := mergeSortWithIndexStorage le split.2
    let merge := mergeWithIndexStorage le left.result.value right.result.value
    let n := (x::y::xs).length
    let resident := n+split.1.val.length+split.2.val.length+
      left.result.value.length+right.result.value.length+merge.result.value.length
    ⟨⟨merge.result.value,left.result.steps+right.result.steps+merge.result.steps⟩,
      3*n+left.indexReads+right.indexReads+merge.indexReads,
      n+left.indexWrites+right.indexWrites+merge.indexWrites,
      resident+max left.peakIndexSlots (max right.peakIndexSlots merge.peakIndexSlots),
      1+max left.peakFrames (max right.peakFrames merge.peakFrames)⟩
termination_by xs => xs.length

private theorem parent_slots {l n : ℕ} (h : l < n) : 4*n+8*l^2 ≤ 8*n^2 := by
  have h' : l+1 ≤ n := h
  nlinarith only [Nat.mul_le_mul_left n h',Nat.mul_le_mul_left l h']

open List.MergeSort.Internal in
theorem mergeSortWithIndexStorage_spec {A : Type*} (le : A → A → Bool) : ∀ xs : List A,
    let out := mergeSortWithIndexStorage le xs
    let n := xs.length
    out.result = workMergeSort le xs ∧
      out.indexReads ≤ 8*n^2 ∧ out.indexWrites ≤ 8*n^2 ∧
      out.peakIndexSlots ≤ 8*n^2 ∧ out.peakFrames ≤ 2*n+1
  | [] => by simp [mergeSortWithIndexStorage,workMergeSort]
  | [a] => by simp [mergeSortWithIndexStorage,workMergeSort]
  | a::b::xs => by
    let split := splitInTwo ⟨a::b::xs,rfl⟩
    let L := split.1.val
    let R := split.2.val
    let n := (a::b::xs).length
    have hL : L.length = (n+1)/2 := split.1.2
    have hR : R.length = n/2 := split.2.2
    have hn : 2 ≤ n := by simp [n]
    have hl : 0 < L.length := by omega
    have hr : 0 < R.length := by omega
    have hLt : L.length < n := by omega
    have hRt : R.length < n := by omega
    have hsum : L.length+R.length = n := by omega
    let left := mergeSortWithIndexStorage le L
    let right := mergeSortWithIndexStorage le R
    let merge := mergeWithIndexStorage le left.result.value right.result.value
    obtain ⟨hlV,hlR,hlW,hlP,hlF⟩ := mergeSortWithIndexStorage_spec le L
    obtain ⟨hrV,hrR,hrW,hrP,hrF⟩ := mergeSortWithIndexStorage_spec le R
    obtain ⟨hmV,hmR,hmW,hmP,hmF⟩ := mergeWithIndexStorage_spec le left.result.value right.result.value
    have hLeft : left.result.value.length = L.length := by
      rw [show left.result = _ from hlV,(workMergeSort_spec le L).1,List.length_mergeSort]
    have hRight : right.result.value.length = R.length := by
      rw [show right.result = _ from hrV,(workMergeSort_spec le R).1,List.length_mergeSort]
    have hMerge : merge.result.value.length = n := by
      rw [show merge.result = _ from hmV,(workMerge_spec le _ _).1,List.length_merge,hLeft,hRight,hsum]
    have hReads : merge.indexReads ≤ 2*n := by rwa [hLeft,hRight,hsum] at hmR
    have hWrites : merge.indexWrites ≤ n := by rwa [hLeft,hRight,hsum] at hmW
    have hPeak : merge.peakIndexSlots ≤ 2*n^2 := by rwa [hLeft,hRight,hsum] at hmP
    have hFrames : merge.peakFrames ≤ n+1 := by rwa [hLeft,hRight,hsum] at hmF
    have hF (z : ℕ) (hz : z < n) : 1+(2*z+1) ≤ 2*n+1 := by omega
    have hCross : n ≤ 2*L.length*R.length := by
      nlinarith only [hsum,Nat.mul_le_mul_left L.length hr,Nat.mul_le_mul_right R.length hl]
    rw [mergeSortWithIndexStorage,workMergeSort]
    change (⟨merge.result.value,left.result.steps+right.result.steps+merge.result.steps⟩ : RationalWork (List A)) =
        ⟨(workMerge le (workMergeSort le L).value (workMergeSort le R).value).value,
          (workMergeSort le L).steps+(workMergeSort le R).steps+
            (workMerge le (workMergeSort le L).value (workMergeSort le R).value).steps⟩ ∧
      3*n+left.indexReads+right.indexReads+merge.indexReads ≤ 8*n^2 ∧
      n+left.indexWrites+right.indexWrites+merge.indexWrites ≤ 8*n^2 ∧
      (n+L.length+R.length+left.result.value.length+right.result.value.length+merge.result.value.length)+
        max left.peakIndexSlots (max right.peakIndexSlots merge.peakIndexSlots) ≤ 8*n^2 ∧
      1+max left.peakFrames (max right.peakFrames merge.peakFrames) ≤ 2*n+1
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [show merge.result = _ from hmV,show left.result = _ from hlV,show right.result = _ from hrV]
    · nlinarith only [hlR,hrR,hReads,hsum,hCross]
    · nlinarith only [hlW,hrW,hWrites,hsum,hCross]
    · rw [hLeft,hRight,hMerge,show n+L.length+R.length+L.length+R.length+n = 4*n by omega]
      rw [← Nat.add_max_add_left,← Nat.add_max_add_left]
      exact max_le ((Nat.add_le_add_left hlP _).trans (parent_slots hLt))
        (max_le ((Nat.add_le_add_left hrP _).trans (parent_slots hRt))
          ((Nat.add_le_add_left hPeak _).trans (by nlinarith [Nat.le_mul_self n])))
    · rw [← Nat.add_max_add_left,← Nat.add_max_add_left]
      exact max_le ((Nat.add_le_add_left hlF _).trans (hF _ hLt))
        (max_le ((Nat.add_le_add_left hrF _).trans (hF _ hRt))
          ((Nat.add_le_add_left hFrames _).trans (by omega)))
termination_by xs => xs.length

end LeanPapers.LowRankCuts
