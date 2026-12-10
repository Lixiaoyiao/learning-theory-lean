import LeanPapers.LowRankCuts.JacobiWork

/-! Scalar work in maximal pivot selection and rational rotation construction. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def workArgmax {X : Type*} (f : X → RationalWork ℚ) :
    List X → Option X → RationalWork (Option X)
  | [], best => ⟨best, 0⟩
  | x :: xs, none => workArgmax f xs (some x)
  | x :: xs, some y =>
    let a := f x
    let b := f y
    let out := workArgmax f xs (if b.value < a.value then some x else some y)
    ⟨out.value, a.steps + b.steps + 1 + out.steps⟩

theorem workArgmax_spec {X : Type*} (f : X → RationalWork ℚ) (xs : List X) (best : Option X)
    (C : ℕ) (hC : ∀ x, (f x).steps ≤ C) :
    (workArgmax f xs best).value = xs.foldl (List.argAux fun x y => (f y).value < (f x).value) best ∧
      (workArgmax f xs best).steps ≤ xs.length * (2 * C + 1) := by
  induction xs generalizing best with
  | nil => simp [workArgmax]
  | cons x xs ih =>
    cases best with
    | none =>
      obtain ⟨hv, hs⟩ := ih (some x)
      exact ⟨by simp only [workArgmax, List.foldl_cons, List.argAux, hv],
        hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    | some y =>
      let next := if (f y).value < (f x).value then some x else some y
      obtain ⟨hv, hs⟩ := ih next
      constructor
      · exact hv
      · change (f x).steps + (f y).steps + 1 + (workArgmax f xs next).steps ≤ _
        have hx := hC x
        have hy := hC y
        exact (Nat.add_le_add (by omega : (f x).steps + (f y).steps + 1 ≤ 2 * C + 1) hs).trans_eq
          (by simp only [List.length_cons, Nat.succ_mul]; rw [Nat.add_comm])

theorem offDiagonalPairs_length_le (m : ℕ) : (offDiagonalPairs m).length ≤ m ^ 2 := by
  unfold offDiagonalPairs
  have h (l : List (Fin m)) : (l.flatMap fun i =>
      ((List.finRange m).filter fun j => i ≠ j).map (i, ·)).length ≤ l.length * m := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
      have hh : ((List.finRange m).filter fun j => decide (i ≠ j)).length ≤ m :=
        (List.length_filter_le ..).trans (by simp)
      omega
  simpa only [List.length_finRange, pow_two] using h (List.finRange m)

def workOffEnergy {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) : RationalWork ℚ :=
  workFinSum m (fun i => workFinSum m (fun j =>
    if i = j then ⟨0, 0⟩ else ⟨A i j * A i j, 1⟩))

theorem workOffEnergy_spec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) :
    (workOffEnergy A).value = rationalOffEnergy A ∧ (workOffEnergy A).steps ≤ m * (2 * m + 1) := by
  constructor
  · simp only [workOffEnergy, (workFinSum_spec _ _).1, rationalOffEnergy, pow_two, apply_ite]
  · rw [workOffEnergy, (workFinSum_spec _ _).2]
    have hsum : (∑ i : Fin m, (workFinSum m (fun j =>
        if i = j then ⟨0, 0⟩ else ⟨A i j * A i j, 1⟩)).steps) ≤ ∑ _i : Fin m, 2 * m := by
      apply Finset.sum_le_sum
      intro i _
      rw [(workFinSum_spec _ _).2]
      calc
        _ ≤ m + ∑ _j : Fin m, 1 := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro j _
          split
          · exact Nat.zero_le _
          · exact le_rfl
        _ = _ := by simp; omega
    exact (Nat.add_le_add_left hsum m).trans_eq (by simp; ring)

def workLargestPivot {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) :
    RationalWork (Option (Fin m × Fin m)) :=
  workArgmax (fun p => ⟨|A p.1 p.2|, 2⟩) (offDiagonalPairs m) none

theorem workLargestPivot_spec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) :
    (workLargestPivot A).value = largestRationalPivot A ∧
      (workLargestPivot A).steps ≤ 5 * m ^ 2 := by
  have h := workArgmax_spec (fun p : Fin m × Fin m => ⟨|A p.1 p.2|, 2⟩)
    (offDiagonalPairs m) none 2 (fun _ => le_rfl)
  exact ⟨h.1, h.2.trans (by have := Nat.mul_le_mul_right 5 (offDiagonalPairs_length_le m); omega)⟩

def workPivotParameter (b δ : ℚ) (depth : ℕ) : RationalWork ℚ :=
  let v := workDyadicBracket (workNormalizedPivot |b| |δ|) depth
  let t := v.value.1
  ⟨if (0 ≤ b ↔ 0 ≤ δ) then t else -t, v.steps + 7⟩

theorem workPivotParameter_spec (b δ : ℚ) (depth : ℕ) :
    (workPivotParameter b δ depth).value = jacobiParameter b δ depth ∧
      (workPivotParameter b δ depth).steps ≤ 16 * depth + 7 := by
  have hf (x : ℚ) : (workNormalizedPivot |b| |δ| x).steps ≤ 13 := le_rfl
  have h := workDyadicBracket_spec _ _ hf depth
  constructor
  · dsimp only [workPivotParameter, jacobiParameter]
    rw [h.1]
    simp only [(workNormalizedPivot_spec _ _ _).1]
  · exact (Nat.add_le_add_right h.2 7).trans_eq (by omega)

def workPivotFrame {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (depth : ℕ)
    {p q : Fin m} (hpq : p ≠ q) : RationalWork (Matrix (Fin m) (Fin m) ℚ) :=
  let v := workPivotParameter (A p q) (A p p - A q q) depth
  let t := v.value
  let c := rationalCos t
  let s := rationalSin t
  let e := (pivotEquiv p q hpq).symm
  let coeff : Matrix (Bool ⊕ PivotRest p q) (Bool ⊕ PivotRest p q) ℚ
    | .inl false, .inl false | .inl true, .inl true => c
    | .inl false, .inl true => -s
    | .inl true, .inl false => s
    | .inr i, .inr j => if i = j then 1 else 0
    | _, _ => 0
  ⟨materializeMatrix (coeff.submatrix e e), v.steps + 10 + m ^ 2⟩

theorem workPivotFrame_spec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (depth : ℕ)
    {p q : Fin m} (hpq : p ≠ q) :
    (workPivotFrame A depth hpq).value = matrixPivotRotation A depth hpq ∧
      (workPivotFrame A depth hpq).steps ≤ 16 * depth + 17 + m ^ 2 := by
  obtain ⟨hv, hs⟩ := workPivotParameter_spec (A p q) (A p p - A q q) depth
  constructor
  · dsimp only [workPivotFrame, matrixPivotRotation]
    rw [materializeMatrix_eq, hv]
    ext i j
    simp only [Matrix.submatrix_apply]
    rcases (pivotEquiv p q hpq).symm i with (⟨⟩ | ⟨⟩) | i <;>
      rcases (pivotEquiv p q hpq).symm j with (⟨⟩ | ⟨⟩) | j <;> rfl
  · dsimp only [workPivotFrame]
    omega

def jacobiRoundWorkBound (m depth : ℕ) : ℕ := m * (2 * m + 1) + 2 + 6 * m ^ 2 + 16 * depth + 17

def workJacobiRound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    RationalWork (Matrix (Fin m) (Fin m) ℚ) :=
  let off := workOffEnergy A
  if off.value ≤ τ ^ 2 then ⟨1, off.steps + 2⟩ else
    let candidate := workLargestPivot A
    match candidate.value with
    | none => ⟨1, off.steps + 2 + candidate.steps⟩
    | some (p, q) =>
      if hpq : p ≠ q then
        let frame := workPivotFrame A depth hpq
        ⟨frame.value, off.steps + 2 + candidate.steps + frame.steps⟩
      else ⟨1, off.steps + 2 + candidate.steps⟩

theorem workJacobiRound_spec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    (workJacobiRound A τ depth).value = rationalJacobiRound A τ depth ∧
      (workJacobiRound A τ depth).steps ≤ jacobiRoundWorkBound m depth := by
  obtain ⟨hv, hs⟩ := workOffEnergy_spec A
  obtain ⟨hp, hc⟩ := workLargestPivot_spec A
  unfold jacobiRoundWorkBound workJacobiRound rationalJacobiRound
  dsimp only
  by_cases hz : rationalOffEnergy A ≤ τ ^ 2
  · have hz' : (workOffEnergy A).value ≤ τ ^ 2 := by rwa [hv]
    rw [if_pos hz, if_pos hz']
    exact ⟨rfl, by change (workOffEnergy A).steps + 2 ≤ _; omega⟩
  · have hz' : ¬(workOffEnergy A).value ≤ τ ^ 2 := by rwa [hv]
    rw [if_neg hz, if_neg hz']
    rw [hp]
    split
    · rename_i he
      refine ⟨?_, by change (workOffEnergy A).steps + 2 + (workLargestPivot A).steps ≤ _; omega⟩
      split
      · rfl
      · rename_i p q hh
        rw [he] at hh
        contradiction
    · rename_i p q he
      have hne := (largestRationalPivot_spec he).1
      simp only [dif_pos hne]
      obtain ⟨hf, hs'⟩ := workPivotFrame_spec A depth hne
      constructor
      · split
        · rename_i hh
          rw [he] at hh
          contradiction
        · rename_i p' q' hh
          rw [he] at hh
          cases hh
          exact hf
      · change (workOffEnergy A).steps + 2 + (workLargestPivot A).steps +
          (workPivotFrame A depth hne).steps ≤ _
        omega

def workJacobiRun {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    ℕ → RationalWork (Matrix (Fin m) (Fin m) ℚ × Matrix (Fin m) (Fin m) ℚ)
  | 0 => ⟨(materializeMatrix A, 1), 0⟩
  | k + 1 =>
    let prev := workJacobiRun A τ depth k
    let pivot := workJacobiRound prev.value.1 τ depth
    let Q := pivot.value
    let L := workMatrixProduct Qᵀ prev.value.1
    let B := workMatrixProduct L.value Q
    let U := workMatrixProduct prev.value.2 Q
    ⟨(B.value, U.value), prev.steps + pivot.steps + L.steps + B.steps + U.steps⟩

theorem workJacobiRun_spec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (τ : ℚ) (depth rounds : ℕ) :
    (workJacobiRun A τ depth rounds).value = rationalJacobiEager A τ depth rounds ∧
      (workJacobiRun A τ depth rounds).steps ≤ rounds * (jacobiRoundWorkBound m depth + 6 * m ^ 3) := by
  induction rounds with
  | zero => simp [workJacobiRun, rationalJacobiEager]
  | succ rounds ih =>
    obtain ⟨hv, hs⟩ := ih
    have hp := (workJacobiRound_spec (workJacobiRun A τ depth rounds).value.1 τ depth).2
    constructor
    · simp only [workJacobiRun, rationalJacobiEager, hv, (workJacobiRound_spec _ _ _).1,
        (workMatrixProduct_spec _ _).1, materializeMatrix_eq]
    · simp only [workJacobiRun, (workMatrixProduct_spec _ _).2, Nat.succ_mul]
      nlinarith

end LeanPapers.LowRankCuts
