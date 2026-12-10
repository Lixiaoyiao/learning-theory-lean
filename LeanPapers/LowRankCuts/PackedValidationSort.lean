import LeanPapers.LowRankCuts.PackedBoostEvaluation
import LeanPapers.LowRankCuts.BinaryMedianTrace

/-! Track the live value slots of the exact merge sort used by validation. -/

namespace LeanPapers.LowRankCuts

structure SortSlotWork (A : Type*) where
  arithmetic : RationalWork (List A)
  peakSlots : ℕ

private def mergeWithSlots {A : Type*} (le : A → A → Bool) :
    (xs ys : List A) → SortSlotWork A
  | [], ys => ⟨⟨ys,0⟩,ys.length⟩
  | xs, [] => ⟨⟨xs,0⟩,xs.length⟩
  | x :: xs, y :: ys =>
    let here := (x :: xs).length+(y :: ys).length+2
    if le x y then
      let rest := mergeWithSlots le xs (y :: ys)
      ⟨⟨x :: rest.arithmetic.value,rest.arithmetic.steps+1⟩,max here (1+rest.peakSlots)⟩
    else
      let rest := mergeWithSlots le (x :: xs) ys
      ⟨⟨y :: rest.arithmetic.value,rest.arithmetic.steps+1⟩,max here (1+rest.peakSlots)⟩
termination_by xs ys => xs.length+ys.length

private theorem mergeWithSlots_spec {A : Type*} (le : A → A → Bool) : ∀ xs ys : List A,
    (mergeWithSlots le xs ys).arithmetic = workMerge le xs ys ∧
      (mergeWithSlots le xs ys).peakSlots ≤ xs.length+ys.length+2
  | [], ys => by simp [mergeWithSlots,workMerge]
  | x :: xs, [] => by simp [mergeWithSlots,workMerge]
  | x :: xs, y :: ys => by
    by_cases h : le x y
    · obtain ⟨hv,hp⟩ := mergeWithSlots_spec le xs (y :: ys)
      simp only [mergeWithSlots,workMerge,if_pos h,hv,max_le_iff,List.length_cons]
      exact ⟨trivial,le_rfl,by simp only [List.length_cons] at hp; omega⟩
    · obtain ⟨hv,hp⟩ := mergeWithSlots_spec le (x :: xs) ys
      simp only [mergeWithSlots,workMerge,if_neg h,hv,max_le_iff,List.length_cons]
      exact ⟨trivial,le_rfl,by simp only [List.length_cons] at hp; omega⟩
termination_by xs ys => xs.length+ys.length

open List.MergeSort.Internal in
/-- Count list value slots through splitting, both recursive calls and
merge. Inputs, split lists, and a completed half can coexist. -/
def sortWithSlots {A : Type*} (le : A → A → Bool) : (xs : List A) → SortSlotWork A
  | [] => ⟨⟨[],0⟩,0⟩
  | [x] => ⟨⟨[x],0⟩,1⟩
  | x :: y :: xs =>
    let split := splitInTwo ⟨x :: y :: xs,rfl⟩
    have := by simpa using split.1.2
    have := by simpa using split.2.2
    let l := sortWithSlots le split.1.val
    let r := sortWithSlots le split.2.val
    let m := mergeWithSlots le l.arithmetic.value r.arithmetic.value
    ⟨⟨m.arithmetic.value,l.arithmetic.steps+r.arithmetic.steps+m.arithmetic.steps⟩,
      3*(x :: y :: xs).length+max l.peakSlots (max r.peakSlots m.peakSlots)⟩
termination_by xs => xs.length

private theorem sortSlots_child {l n : ℕ} (h : l < n) : 3*n+(4*l^2+2) ≤ 4*n^2+2 := by
  have h₁ := Nat.mul_le_mul_left l h.le
  have h₂ := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
  simp only [Nat.mul_succ] at h₂
  nlinarith

private theorem addMax_le {w a b B : ℕ} (ha : w+a ≤ B) (hb : w+b ≤ B) : w+max a b ≤ B := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

open List.MergeSort.Internal in
private theorem sortWithSlots_spec {A : Type*} (le : A → A → Bool) : ∀ xs : List A,
    (sortWithSlots le xs).arithmetic = workMergeSort le xs ∧
      (sortWithSlots le xs).peakSlots ≤ 4*xs.length^2+2
  | [] => by simp [sortWithSlots,workMergeSort]
  | [x] => by simp [sortWithSlots,workMergeSort]
  | x :: y :: xs => by
    let N := (x :: y :: xs).length
    let split := splitInTwo ⟨x :: y :: xs,rfl⟩
    let L := split.1.val
    let R := split.2.val
    have hL : L.length = (N+1)/2 := split.1.2
    have hR : R.length = N/2 := split.2.2
    have hLt : L.length < N := by dsimp only [N,List.length_cons] at *; omega
    have hRt : R.length < N := by dsimp only [N,List.length_cons] at *; omega
    have hS : L.length+R.length = N := by omega
    obtain ⟨hLv,hLp⟩ := sortWithSlots_spec le L
    obtain ⟨hRv,hRp⟩ := sortWithSlots_spec le R
    let l := sortWithSlots le L
    let r := sortWithSlots le R
    let m := mergeWithSlots le l.arithmetic.value r.arithmetic.value
    obtain ⟨hMv,hMp⟩ := mergeWithSlots_spec le l.arithmetic.value r.arithmetic.value
    have hLeftLen : l.arithmetic.value.length = L.length := by
      change (sortWithSlots le L).arithmetic.value.length = _
      rw [hLv,(workMergeSort_spec le L).1,List.length_mergeSort]
    have hRightLen : r.arithmetic.value.length = R.length := by
      change (sortWithSlots le R).arithmetic.value.length = _
      rw [hRv,(workMergeSort_spec le R).1,List.length_mergeSort]
    rw [hLeftLen,hRightLen,hS] at hMp
    rw [sortWithSlots,workMergeSort]
    change RationalWork.mk m.arithmetic.value (l.arithmetic.steps+r.arithmetic.steps+m.arithmetic.steps) =
      ⟨(workMerge le (workMergeSort le L).value (workMergeSort le R).value).value,
        (workMergeSort le L).steps+(workMergeSort le R).steps+
          (workMerge le (workMergeSort le L).value (workMergeSort le R).value).steps⟩ ∧
      3*N+max l.peakSlots (max r.peakSlots m.peakSlots) ≤ 4*N^2+2
    refine ⟨?_,?_⟩
    · dsimp only [m,l,r] at hMv ⊢
      rw [hMv,hLv,hRv]
    · refine addMax_le ((Nat.add_le_add_left hLp _).trans (sortSlots_child hLt))
        (addMax_le ((Nat.add_le_add_left hRp _).trans (sortSlots_child hRt)) ?_)
      have hN : 1 ≤ N := by simp [N]
      exact (Nat.add_le_add_left hMp _).trans (by nlinarith [Nat.mul_le_mul_left N hN])
termination_by xs => xs.length

def packedValidationMedian {w : ℕ} (xs : List (BinaryFraction w)) :
    SerialKernelWork (BinaryFraction w) :=
  let sorted := sortWithSlots (fun a b => !(binaryFractionLt b a).value) xs
  ⟨⟨sorted.arithmetic.value.getD (xs.length/2) (binaryFractionZero w),
    sorted.arithmetic.steps*(binaryComparisonGateBound w+1)⟩,0,0,
    (sorted.peakSlots+1)*registerCellWidth w⟩

theorem packedValidationMedian_spec {w : ℕ} (xs : List (BinaryFraction w)) :
    let out := packedValidationMedian xs
    out.arithmetic = binaryMedian xs ∧
      out.peakRegisterBits ≤ (4*xs.length^2+3)*registerCellWidth w := by
  obtain ⟨hv,hp⟩ := sortWithSlots_spec (fun a b : BinaryFraction w => !(binaryFractionLt b a).value) xs
  constructor
  · simp only [packedValidationMedian,binaryMedian,binaryMergeSort,id_eq,hv]
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hp 1)

end LeanPapers.LowRankCuts
