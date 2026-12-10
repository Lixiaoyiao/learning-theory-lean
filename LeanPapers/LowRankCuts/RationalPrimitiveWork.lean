import LeanPapers.LowRankCuts.RationalParameterBounds
import LeanPapers.LowRankCuts.JacobiEvaluation

/-!
Reference instrumentation for scalar rational arithmetic, comparisons,
and the finite loops used by the rational learner. Each scalar operation
has unit work here. Boolean control and data placement carry no rational work.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

structure RationalWork (A : Type*) where
  value : A
  steps : ℕ

def workFinSum : (n : ℕ) → (Fin n → RationalWork ℚ) → RationalWork ℚ
  | 0, _ => ⟨0, 0⟩
  | n + 1, f =>
    let z := f 0
    let rest := workFinSum n (f ∘ Fin.succ)
    ⟨z.value + rest.value, z.steps + rest.steps + 1⟩

theorem workFinSum_spec (n : ℕ) (f : Fin n → RationalWork ℚ) :
    (workFinSum n f).value = ∑ i, (f i).value ∧
      (workFinSum n f).steps = n + ∑ i, (f i).steps := by
  induction n with
  | zero => simp [workFinSum]
  | succ n ih =>
    obtain ⟨hv, hs⟩ := ih (f ∘ Fin.succ)
    simp only [Function.comp_def] at hv hs
    constructor
    · simp only [workFinSum, hv, Function.comp_def, Fin.sum_univ_succ]
    · simp only [workFinSum, hs, Function.comp_def, Fin.sum_univ_succ]
      omega

def workMatrixProduct {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin c) ℚ) :
    RationalWork (Matrix (Fin a) (Fin c) ℚ) :=
  let cells := Vector.ofFn fun i => Vector.ofFn fun j =>
    workFinSum b (fun k => ⟨A i k * B k j, 1⟩)
  ⟨fun i j => ((cells.get i).get j).value, ∑ i, ∑ j, ((cells.get i).get j).steps⟩

theorem workMatrixProduct_spec {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ)
    (B : Matrix (Fin b) (Fin c) ℚ) :
    (workMatrixProduct A B).value = A * B ∧
      (workMatrixProduct A B).steps = 2 * a * b * c := by
  have hv {n : ℕ} {X : Type} (f : Fin n → X) (i : Fin n) :
      (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
  constructor
  · ext i j
    simp only [workMatrixProduct, hv, Matrix.mul_apply, (workFinSum_spec _ _).1]
  · simp only [workMatrixProduct, hv, (workFinSum_spec _ _).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
    ring

def workSampleSum {Ω : Type*} (f : Ω → RationalWork ℚ) :
    (m : ℕ) → Samples Ω m → RationalWork ℚ
  | 0, _ => ⟨0, 0⟩
  | m + 1, z =>
    let x := f z.1
    let xs := workSampleSum f m z.2
    ⟨x.value + xs.value, x.steps + xs.steps + 1⟩

theorem workSampleSum_spec {Ω : Type*} (f : Ω → RationalWork ℚ) (m : ℕ) (z : Samples Ω m)
    (C : ℕ) (hC : ∀ x, (f x).steps ≤ C) :
    (workSampleSum f m z).value = rationalSampleSum (fun x => (f x).value) m z ∧
      (workSampleSum f m z).steps ≤ m * (C + 1) := by
  induction m with
  | zero => simp [workSampleSum, rationalSampleSum]
  | succ m ih =>
    obtain ⟨hv, hs⟩ := ih z.2
    constructor
    · simp only [workSampleSum, rationalSampleSum, hv]
    · simp only [workSampleSum, Nat.succ_mul]
      have hx := hC z.1
      omega

def workSampleMean {Ω : Type*} (f : Ω → RationalWork ℚ) (m : ℕ) (z : Samples Ω m) :
    RationalWork ℚ :=
  let result := workSampleSum f m z
  ⟨result.value / m, result.steps + 1⟩

theorem workSampleMean_spec {Ω : Type*} (f : Ω → RationalWork ℚ) (m : ℕ) (z : Samples Ω m)
    (C : ℕ) (hC : ∀ x, (f x).steps ≤ C) :
    (workSampleMean f m z).value = rationalSampleMean (fun x => (f x).value) m z ∧
      (workSampleMean f m z).steps ≤ m * (C + 1) + 1 := by
  obtain ⟨hv, hs⟩ := workSampleSum_spec f m z C hC
  exact ⟨by simp only [workSampleMean, rationalSampleMean, hv], Nat.add_le_add_right hs 1⟩

def workMerge {A : Type*} (le : A → A → Bool) :
    List A → List A → RationalWork (List A)
  | [], ys => ⟨ys, 0⟩
  | xs, [] => ⟨xs, 0⟩
  | x :: xs, y :: ys =>
    if le x y then
      let out := workMerge le xs (y :: ys)
      ⟨x :: out.value, out.steps + 1⟩
    else
      let out := workMerge le (x :: xs) ys
      ⟨y :: out.value, out.steps + 1⟩

theorem workMerge_spec {A : Type*} (le : A → A → Bool) : ∀ xs ys : List A,
    (workMerge le xs ys).value = xs.merge ys le ∧ (workMerge le xs ys).steps ≤ xs.length + ys.length
  | [], ys => by simp [workMerge]
  | xs, [] => by cases xs <;> simp [workMerge]
  | x :: xs, y :: ys => by
    by_cases h : le x y
    · obtain ⟨hv, hs⟩ := workMerge_spec le xs (y :: ys)
      constructor
      · simp only [workMerge, List.merge, if_pos h, hv]
      · rw [workMerge, if_pos h]
        exact (Nat.add_le_add_right hs 1).trans_eq (by simp only [List.length_cons]; omega)
    · obtain ⟨hv, hs⟩ := workMerge_spec le (x :: xs) ys
      constructor
      · simp only [workMerge, List.merge, if_neg h, hv]
      · rw [workMerge, if_neg h]
        exact (Nat.add_le_add_right hs 1).trans_eq (by simp only [List.length_cons]; omega)
termination_by xs ys => xs.length + ys.length

open List.MergeSort.Internal in
def workMergeSort {A : Type*} (le : A → A → Bool) : (xs : List A) → RationalWork (List A)
  | [] => ⟨[], 0⟩
  | [x] => ⟨[x], 0⟩
  | x :: y :: xs =>
    let split := splitInTwo ⟨x :: y :: xs, rfl⟩
    have := by simpa using split.1.2
    have := by simpa using split.2.2
    let l := workMergeSort le split.1
    let r := workMergeSort le split.2
    let merged := workMerge le l.value r.value
    ⟨merged.value, l.steps + r.steps + merged.steps⟩
termination_by xs => xs.length

open List.MergeSort.Internal in
theorem workMergeSort_spec {A : Type*} (le : A → A → Bool) : ∀ xs : List A,
    (workMergeSort le xs).value = xs.mergeSort le ∧ (workMergeSort le xs).steps ≤ xs.length ^ 2
  | [] => by simp [workMergeSort]
  | [a] => by simp [workMergeSort]
  | a :: b :: xs => by
    let split := splitInTwo ⟨a :: b :: xs, rfl⟩
    let L := split.1.val
    let R := split.2.val
    have hL : L.length = ((a :: b :: xs).length + 1) / 2 := split.1.2
    have hR : R.length = (a :: b :: xs).length / 2 := split.2.2
    have hLt : L.length < (a :: b :: xs).length := by simp only [List.length_cons] at *; omega
    have hRt : R.length < (a :: b :: xs).length := by simp only [List.length_cons] at *; omega
    have hl : 0 < L.length := by simp only [List.length_cons] at *; omega
    have hr : 0 < R.length := by simp only [List.length_cons] at *; omega
    have hn : L.length + R.length = (a :: b :: xs).length := by
      simp only [List.length_cons] at *
      omega
    obtain ⟨hlv, hls⟩ := workMergeSort_spec le L
    obtain ⟨hrv, hrs⟩ := workMergeSort_spec le R
    obtain ⟨hmv, hms⟩ := workMerge_spec le (workMergeSort le L).value (workMergeSort le R).value
    rw [hlv, hrv, List.length_mergeSort, List.length_mergeSort] at hms
    rw [workMergeSort, List.mergeSort]
    change (workMerge le (workMergeSort le L).value (workMergeSort le R).value).value =
      (L.mergeSort le).merge (R.mergeSort le) le ∧
      (workMergeSort le L).steps + (workMergeSort le R).steps +
        (workMerge le (workMergeSort le L).value (workMergeSort le R).value).steps ≤
        (a :: b :: xs).length ^ 2
    refine ⟨hmv.trans (by rw [hlv, hrv]), ?_⟩
    have hn' : L.length + R.length ≤ 2 * L.length * R.length := by
      have hil : 1 ≤ L.length := hl
      have hir : 1 ≤ R.length := hr
      nlinarith [Nat.mul_le_mul_left L.length hir, Nat.mul_le_mul_right R.length hil]
    rw [← hn]
    rw [hlv, hrv]
    nlinarith
termination_by xs => xs.length

def workMedianOfMeans {Ω : Type*} (f : Ω → RationalWork ℚ) (m b : ℕ)
    (z : Samples (Samples Ω m) b) : RationalWork ℚ :=
  let blocks := sampleValues (workSampleMean f m) b z
  let sorted := workMergeSort (fun a b : ℚ => decide (a ≤ b)) (blocks.map RationalWork.value)
  ⟨sorted.value.getD (b / 2) 0, (blocks.map RationalWork.steps).sum + sorted.steps⟩

theorem workMedianOfMeans_spec {Ω : Type*} (f : Ω → RationalWork ℚ) (m b : ℕ)
    (z : Samples (Samples Ω m) b) (C : ℕ) (hC : ∀ x, (f x).steps ≤ C) :
    (workMedianOfMeans f m b z).value = rationalMedianOfMeans (fun x => (f x).value) m b z ∧
      (workMedianOfMeans f m b z).steps ≤ b * (m * (C + 1) + 1) + b ^ 2 := by
  let blocks := sampleValues (workSampleMean f m) b z
  obtain ⟨hv, hs⟩ := workMergeSort_spec (fun a b : ℚ => decide (a ≤ b)) (blocks.map RationalWork.value)
  have hlen : blocks.length = b := sampleValues_length _ _ _
  have hva : blocks.map RationalWork.value = sampleValues
      (rationalSampleMean (fun x => (f x).value) m) b z := by
    rw [sampleValues_map]
    congr 1
    funext draw
    exact (workSampleMean_spec f m draw C hC).1
  have hsum : (blocks.map RationalWork.steps).sum ≤ b * (m * (C + 1) + 1) := by
    change ((sampleValues (workSampleMean f m) b z).map RationalWork.steps).sum ≤ _
    clear hs hv hva hlen blocks
    induction b with
    | zero => simp [sampleValues]
    | succ n ih =>
      change (workSampleMean f m z.1).steps +
        ((sampleValues (workSampleMean f m) n z.2).map RationalWork.steps).sum ≤ _
      rw [Nat.succ_mul]
      have h := (workSampleMean_spec f m z.1 C hC).2
      have hh := ih z.2
      omega
  constructor
  · unfold rationalMedianOfMeans median
    rw [sampleValues_length]
    change (workMergeSort (fun a b : ℚ => decide (a ≤ b)) (blocks.map RationalWork.value)).value.getD
      (b / 2) 0 = _
    rw [hv, hva]
  · change (blocks.map RationalWork.steps).sum +
      (workMergeSort (fun a b : ℚ => decide (a ≤ b)) (blocks.map RationalWork.value)).steps ≤ _
    simp only [List.length_map, hlen] at hs
    exact Nat.add_le_add hsum hs

end LeanPapers.LowRankCuts
