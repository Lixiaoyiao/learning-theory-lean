import LeanPapers.LowRankCuts.JacobiConvergence

/-! Materialized rational matrices for the Jacobi iteration. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def materializeMatrix {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) :
    Matrix (Fin a) (Fin b) ℚ :=
  let rows := Vector.ofFn fun i => Vector.ofFn (A i)
  fun i j => (rows.get i).get j

@[simp] theorem materializeMatrix_eq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) :
    materializeMatrix A = A := by
  ext i j
  have hget {m : ℕ} {X : Type} (f : Fin m → X) (k : Fin m) :
      (Vector.ofFn f).get k = f k := Vector.getElem_ofFn k.isLt
  simp only [materializeMatrix, hget]

def rationalJacobiEager {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    ℕ → Matrix (Fin m) (Fin m) ℚ × Matrix (Fin m) (Fin m) ℚ
  | 0 => (materializeMatrix A, 1)
  | k + 1 =>
    let (B, U) := rationalJacobiEager A τ depth k
    let Q := rationalJacobiRound B τ depth
    (materializeMatrix (materializeMatrix (Qᵀ * B) * Q), materializeMatrix (U * Q))

theorem rationalJacobiEager_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ)
    (depth rounds : ℕ) :
    rationalJacobiEager A τ depth rounds = rationalJacobi A τ depth rounds := by
  induction rounds with
  | zero => simp [rationalJacobiEager, rationalJacobi]
  | succ rounds ih => simp [rationalJacobiEager, rationalJacobi, ih]

def rationalDiagonalizeEager {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) :
    Matrix (Fin m) (Fin m) ℚ × Matrix (Fin m) (Fin m) ℚ :=
  rationalJacobiEager A τ (dyadicCount (64 * (m : ℚ) / τ))
    (m ^ 2 * dyadicCount (4 / τ ^ 2))

theorem rationalDiagonalizeEager_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) :
    rationalDiagonalizeEager A τ = rationalDiagonalize A τ :=
  rationalJacobiEager_eq A τ _ _

end LeanPapers.LowRankCuts
