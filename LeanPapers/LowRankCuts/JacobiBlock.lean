import LeanPapers.LowRankCuts.Jacobi

/-! Exact rational conjugation at the matrix pivot in Appendix A.3. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

structure JacobiBlock (Rest : Type*) where
  first : ℚ
  second : ℚ
  pivot : ℚ
  coupling : Rest → ℚ × ℚ
  remainder : Matrix Rest Rest ℚ

def JacobiBlock.toMatrix {Rest : Type*} (A : JacobiBlock Rest) :
    Matrix (Bool ⊕ Rest) (Bool ⊕ Rest) ℚ
  | .inl false, .inl false => A.first
  | .inl true, .inl true => A.second
  | .inl _, .inl _ => A.pivot
  | .inl false, .inr j | .inr j, .inl false => (A.coupling j).1
  | .inl true, .inr j | .inr j, .inl true => (A.coupling j).2
  | .inr i, .inr j => A.remainder i j

def rationalPivotRotation {Rest : Type*} [DecidableEq Rest] (t : ℚ) :
    Matrix (Bool ⊕ Rest) (Bool ⊕ Rest) ℚ
  | .inl false, .inl false | .inl true, .inl true => rationalCos t
  | .inl false, .inl true => -rationalSin t
  | .inl true, .inl false => rationalSin t
  | .inr i, .inr j => if i = j then 1 else 0
  | _, _ => 0

def JacobiBlock.rotate {Rest : Type*} (t : ℚ) (A : JacobiBlock Rest) : JacobiBlock Rest :=
  let c := rationalCos t
  let s := rationalSin t
  { first := A.first * c ^ 2 + 2 * A.pivot * c * s + A.second * s ^ 2
    second := A.first * s ^ 2 - 2 * A.pivot * c * s + A.second * c ^ 2
    pivot := A.pivot * (c ^ 2 - s ^ 2) + (A.second - A.first) * c * s
    coupling := fun j => (c * (A.coupling j).1 + s * (A.coupling j).2,
      -s * (A.coupling j).1 + c * (A.coupling j).2)
    remainder := A.remainder }

theorem rationalPivotRotation_orthogonal {Rest : Type*} [Fintype Rest] [DecidableEq Rest] (t : ℚ) :
    let Q : Matrix (Bool ⊕ Rest) (Bool ⊕ Rest) ℚ := rationalPivotRotation t
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  dsimp only
  constructor <;> ext i j <;>
    rcases i with (_ | _) | i <;> rcases j with (_ | _) | j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, rationalPivotRotation, Fintype.sum_sum_type,
      mul_ite, ← pow_two, add_comm, rational_rotation_unit, mul_comm, eq_comm]

theorem jacobiBlock_rotate_conjugation {Rest : Type*} [Fintype Rest] [DecidableEq Rest]
    (t : ℚ) (A : JacobiBlock Rest) :
    (A.rotate t).toMatrix = (rationalPivotRotation t)ᵀ * A.toMatrix * rationalPivotRotation t := by
  ext i j
  rcases i with (_ | _) | i <;> rcases j with (_ | _) | j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type,
      JacobiBlock.toMatrix, rationalPivotRotation, JacobiBlock.rotate, ite_mul, mul_ite] <;>
    ring

def JacobiBlock.offEnergy {Rest : Type*} [Fintype Rest] [DecidableEq Rest] (A : JacobiBlock Rest) : ℚ :=
  2 * A.pivot ^ 2 +
    2 * (∑ j, ((A.coupling j).1 ^ 2 + (A.coupling j).2 ^ 2)) +
    ∑ i : Rest, ∑ j : Rest, if i = j then 0 else A.remainder i j ^ 2

theorem jacobiBlock_offEnergy_eq {Rest : Type*} [Fintype Rest] [DecidableEq Rest] (A : JacobiBlock Rest) :
    A.offEnergy = ∑ i : Bool ⊕ Rest, ∑ j : Bool ⊕ Rest,
      if i = j then 0 else A.toMatrix i j ^ 2 := by
  simp [JacobiBlock.offEnergy, Fintype.sum_sum_type, JacobiBlock.toMatrix, Finset.sum_add_distrib]
  ring

theorem jacobiBlock_offEnergy_rotate {Rest : Type*} [Fintype Rest] [DecidableEq Rest]
    (t : ℚ) (A : JacobiBlock Rest) :
    (A.rotate t).offEnergy = A.offEnergy - 2 * A.pivot ^ 2 + 2 * (A.rotate t).pivot ^ 2 := by
  unfold JacobiBlock.offEnergy
  have hsum : (∑ j, (((A.rotate t).coupling j).1 ^ 2 + ((A.rotate t).coupling j).2 ^ 2)) =
      ∑ j, ((A.coupling j).1 ^ 2 + (A.coupling j).2 ^ 2) := by
    apply Finset.sum_congr rfl
    intro j _
    exact rational_rotation_preserves_squares _ _ _
  rw [hsum]
  change _ = _ - _ + _
  have hrem : (A.rotate t).remainder = A.remainder := rfl
  rw [hrem]
  ring

theorem jacobiBlock_fullEnergy_rotate {Rest : Type*} [Fintype Rest] [DecidableEq Rest]
    (t : ℚ) (A : JacobiBlock Rest) :
    (A.rotate t).offEnergy + (A.rotate t).first ^ 2 + (A.rotate t).second ^ 2 =
      A.offEnergy + A.first ^ 2 + A.second ^ 2 := by
  rw [jacobiBlock_offEnergy_rotate]
  have h :
      2 * (A.rotate t).pivot ^ 2 + (A.rotate t).first ^ 2 + (A.rotate t).second ^ 2 =
        (rationalCos t ^ 2 + rationalSin t ^ 2) ^ 2 *
          (2 * A.pivot ^ 2 + A.first ^ 2 + A.second ^ 2) := by
    unfold JacobiBlock.rotate
    ring
  rw [rational_rotation_unit, one_pow, one_mul] at h
  linarith

end LeanPapers.LowRankCuts
