import LeanPapers.LowRankCuts.JacobiBlock
import Mathlib.Data.List.MinMax

/-! A computable maximal-pivot Jacobi step over rational matrices. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

private theorem rationalCos_neg (t : ℚ) : rationalCos (-t) = rationalCos t := by
  simp [rationalCos]

private theorem rationalSin_neg (t : ℚ) : rationalSin (-t) = -rationalSin t := by
  unfold rationalSin
  rw [neg_sq, mul_neg, neg_div]

def jacobiParameter (b δ : ℚ) (depth : ℕ) : ℚ :=
  let t := (dyadicBracket (normalizedPivot |b| |δ|) depth).1
  if (0 ≤ b ↔ 0 ≤ δ) then t else -t

theorem jacobiParameter_pivot_sq {Rest : Type*} (A : JacobiBlock Rest) (depth : ℕ) :
    let f := normalizedPivot |A.pivot| |A.first - A.second|
    ((A.rotate (jacobiParameter A.pivot (A.first - A.second) depth)).pivot) ^ 2 =
      (f (dyadicBracket f depth).1) ^ 2 := by
  by_cases hb : 0 ≤ A.pivot <;> by_cases hd : 0 ≤ A.first - A.second <;>
    simp only [jacobiParameter, hb, hd, iff_self, true_iff, false_iff, not_true_eq_false,
      not_false_eq_true, if_pos, if_neg, abs_of_nonneg, abs_of_nonpos, le_of_not_ge,
      JacobiBlock.rotate, rationalCos_neg, rationalSin_neg, normalizedPivot] <;> ring

abbrev PivotRest {ι : Type*} (p q : ι) := {i : ι // i ≠ p ∧ i ≠ q}

def pivotEquiv {ι : Type*} [DecidableEq ι] (p q : ι) (hpq : p ≠ q) :
    Bool ⊕ PivotRest p q ≃ ι where
  toFun
    | .inl false => p
    | .inl true => q
    | .inr i => i.val
  invFun i := if h : i = p then .inl false else
    if k : i = q then .inl true else .inr ⟨i, h, k⟩
  left_inv i := by
    rcases i with (_ | _) | ⟨i, hi, hj⟩
    · simp
    · simp [Ne.symm hpq]
    · simp [hi, hj]
  right_inv i := by
    dsimp only
    by_cases hi : i = p
    · simp [hi]
    · by_cases hj : i = q <;> simp [hi, hj, Ne.symm hpq]

variable {m : ℕ}

def matrixPivotBlock (A : Matrix (Fin m) (Fin m) ℚ) (p q : Fin m) : JacobiBlock (PivotRest p q) where
  first := A p p
  second := A q q
  pivot := A p q
  coupling j := (A p j.val, A q j.val)
  remainder i j := A i.val j.val

theorem matrixPivotBlock_toMatrix {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : Aᵀ = A) {p q : Fin m} (hpq : p ≠ q) :
    (matrixPivotBlock A p q).toMatrix = A.submatrix (pivotEquiv p q hpq) (pivotEquiv p q hpq) := by
  have h (i j : Fin m) : A j i = A i j := congrFun (congrFun hA i) j
  ext i j
  rcases i with (_ | _) | i <;> rcases j with (_ | _) | j <;>
    first | rfl | exact h _ _

def rationalOffEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) : ℚ :=
  ∑ i, ∑ j, if i = j then 0 else A i j ^ 2

theorem rationalOffEnergy_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℚ) (e : κ ≃ ι) :
    rationalOffEnergy (A.submatrix e e) = rationalOffEnergy A := by
  unfold rationalOffEnergy
  have h (i j : κ) : i = j ↔ e i = e j := e.injective.eq_iff.symm
  simp only [Matrix.submatrix_apply, h]
  calc
    _ = ∑ i : κ, ∑ j : ι, if e i = j then 0 else A (e i) j ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j => if e i = j then 0 else A (e i) j ^ 2)
    _ = _ := e.sum_comp (fun i => ∑ j, if i = j then 0 else A i j ^ 2)

theorem matrixPivotBlock_offEnergy {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : Aᵀ = A) {p q : Fin m} (hpq : p ≠ q) :
    (matrixPivotBlock A p q).offEnergy = rationalOffEnergy A := by
  rw [jacobiBlock_offEnergy_eq, matrixPivotBlock_toMatrix hA hpq]
  exact rationalOffEnergy_submatrix A _

def matrixPivotRotation (A : Matrix (Fin m) (Fin m) ℚ) (depth : ℕ)
    {p q : Fin m} (hpq : p ≠ q) : Matrix (Fin m) (Fin m) ℚ :=
  let t := jacobiParameter (A p q) (A p p - A q q) depth
  let e := (pivotEquiv p q hpq).symm
  (rationalPivotRotation t).submatrix e e

theorem matrixPivotRotation_orthogonal (A : Matrix (Fin m) (Fin m) ℚ) (depth : ℕ)
    {p q : Fin m} (hpq : p ≠ q) :
    let Q := matrixPivotRotation A depth hpq
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  let t := jacobiParameter (A p q) (A p p - A q q) depth
  let e := (pivotEquiv p q hpq).symm
  let Q : Matrix (Bool ⊕ PivotRest p q) (Bool ⊕ PivotRest p q) ℚ := rationalPivotRotation t
  have h := rationalPivotRotation_orthogonal (Rest := PivotRest p q) t
  change (Qᵀ.submatrix e e) * Q.submatrix e e = 1 ∧
    Q.submatrix e e * (Qᵀ.submatrix e e) = 1
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h.1, h.2, Matrix.submatrix_one_equiv]
  exact ⟨rfl, rfl⟩

theorem matrixPivotRotation_energy {A : Matrix (Fin m) (Fin m) ℚ} (hA : Aᵀ = A) (depth : ℕ)
    {p q : Fin m} (hpq : p ≠ q) :
    let Q := matrixPivotRotation A depth hpq
    let f := normalizedPivot |A p q| |A p p - A q q|
    rationalOffEnergy (Qᵀ * A * Q) =
      rationalOffEnergy A - 2 * A p q ^ 2 + 2 * f (dyadicBracket f depth).1 ^ 2 := by
  let t := jacobiParameter (A p q) (A p p - A q q) depth
  let e := pivotEquiv p q hpq
  let Q := matrixPivotRotation A depth hpq
  let A' := matrixPivotBlock A p q
  let U : Matrix (Bool ⊕ PivotRest p q) (Bool ⊕ PivotRest p q) ℚ := rationalPivotRotation t
  have he (M : Matrix (Bool ⊕ PivotRest p q) (Bool ⊕ PivotRest p q) ℚ) :
      (M.submatrix e.symm e.symm).submatrix e e = M := by ext i j; simp [Matrix.submatrix_apply]
  have hblock : A'.toMatrix = A.submatrix e e := matrixPivotBlock_toMatrix hA hpq
  have hc : (Qᵀ * A * Q).submatrix e e = (A'.rotate t).toMatrix := by
    rw [jacobiBlock_rotate_conjugation]
    rw [← Matrix.submatrix_mul_equiv (Qᵀ * A) Q e e e,
      ← Matrix.submatrix_mul_equiv Qᵀ A e e e]
    change (Uᵀ.submatrix e.symm e.symm).submatrix e e * (A.submatrix e e) *
      (U.submatrix e.symm e.symm).submatrix e e = Uᵀ * A'.toMatrix * U
    rw [he, he, hblock]
  dsimp only
  rw [← rationalOffEnergy_submatrix (Qᵀ * A * Q) e, hc]
  have hr : rationalOffEnergy (A'.rotate t).toMatrix = (A'.rotate t).offEnergy :=
    (jacobiBlock_offEnergy_eq _).symm
  have hb : A'.offEnergy = rationalOffEnergy A := matrixPivotBlock_offEnergy hA hpq
  rw [hr, jacobiBlock_offEnergy_rotate, hb]
  let f := normalizedPivot |A p q| |A p p - A q q|
  have hf := jacobiParameter_pivot_sq A' depth
  change (A'.rotate t).pivot ^ 2 = f (dyadicBracket f depth).1 ^ 2 at hf
  rw [hf]
  rfl

def offDiagonalPairs (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i => ((List.finRange m).filter fun j => i ≠ j).map (i, ·)

theorem mem_offDiagonalPairs (p : Fin m × Fin m) : p ∈ offDiagonalPairs m ↔ p.1 ≠ p.2 := by
  rcases p with ⟨i, j⟩
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h
    obtain ⟨l, hl, he⟩ := List.mem_map.mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simpa using (List.mem_filter.mp hl).2
  · intro h
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨by simp, by simpa using h⟩

def largestRationalPivot (A : Matrix (Fin m) (Fin m) ℚ) : Option (Fin m × Fin m) :=
  (offDiagonalPairs m).argmax fun p => |A p.1 p.2|

theorem largestRationalPivot_spec {A : Matrix (Fin m) (Fin m) ℚ} {p q : Fin m}
    (hpq : largestRationalPivot A = some (p, q)) :
    p ≠ q ∧ ∀ i j, i ≠ j → |A i j| ≤ |A p q| := by
  let f (r : Fin m × Fin m) : ℚ := |A r.1 r.2|
  have hs : (p, q) ∈ (offDiagonalPairs m).argmax f := hpq
  constructor
  · exact (mem_offDiagonalPairs (p, q)).mp (List.argmax_mem hs)
  · intro i j hij
    change f (i, j) ≤ f (p, q)
    exact List.le_of_mem_argmax (f := f) (l := offDiagonalPairs m) (a := (i, j)) (m := (p, q))
      ((mem_offDiagonalPairs (i, j)).mpr hij) hs

theorem rationalOffEnergy_le_of_maximal {A : Matrix (Fin m) (Fin m) ℚ} {p q : Fin m}
    (hmax : ∀ i j, i ≠ j → |A i j| ≤ |A p q|) :
    rationalOffEnergy A ≤ (m : ℚ) ^ 2 * A p q ^ 2 := by
  unfold rationalOffEnergy
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, A p q ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · simpa only [if_pos hij] using sq_nonneg (A p q)
      · simpa [hij, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmax i j hij) 2
    _ = _ := by simp [pow_two, mul_assoc]

end LeanPapers.LowRankCuts
