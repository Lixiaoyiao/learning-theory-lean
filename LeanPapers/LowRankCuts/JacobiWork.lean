import LeanPapers.LowRankCuts.RationalPrimitiveWork
import LeanPapers.LowRankCuts.RationalBitBounds

/-! Scalar operation counts for Jacobi's finite bisections and dense products. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def workDyadicBracket (f : ℚ → RationalWork ℚ) : ℕ → RationalWork (ℚ × ℚ)
  | 0 => ⟨(0, 1 / 2), 0⟩
  | k + 1 =>
    let prior := workDyadicBracket f k
    let mid := (prior.value.1 + prior.value.2) / 2
    let y := f mid
    let result := if 0 < y.value then (mid, prior.value.2) else (prior.value.1, mid)
    ⟨result, prior.steps + y.steps + 3⟩

theorem workDyadicBracket_spec (f : ℚ → RationalWork ℚ) (C : ℕ) (hf : ∀ t, (f t).steps ≤ C) (k : ℕ) :
    (workDyadicBracket f k).value = dyadicBracket (fun t => (f t).value) k ∧
      (workDyadicBracket f k).steps ≤ k * (C + 3) := by
  induction k with
  | zero => simp [workDyadicBracket, dyadicBracket]
  | succ k ih =>
    obtain ⟨hv, hs⟩ := ih
    constructor
    · simp only [workDyadicBracket, dyadicBracket, hv]
    · simp only [workDyadicBracket, Nat.succ_mul]
      have hy := hf (((workDyadicBracket f k).value.1 + (workDyadicBracket f k).value.2) / 2)
      omega

def workNormalizedPivot (b δ t : ℚ) : RationalWork ℚ :=
  let tt := t * t
  let denom := 1 + tt
  let c := (1 - tt) / denom
  let s := (2 * t) / denom
  ⟨b * (c * c - s * s) - δ * c * s, 13⟩

theorem workNormalizedPivot_spec (b δ t : ℚ) :
    (workNormalizedPivot b δ t).value = normalizedPivot b δ t ∧
      (workNormalizedPivot b δ t).steps = 13 := by
  constructor
  · simp only [workNormalizedPivot, normalizedPivot, rationalCos, rationalSin, pow_two]
  · rfl

def workJacobiProducts {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    ℕ → RationalWork (Matrix (Fin m) (Fin m) ℚ × Matrix (Fin m) (Fin m) ℚ)
  | 0 => ⟨(materializeMatrix A, 1), 0⟩
  | k + 1 =>
    let earlier := workJacobiProducts A τ depth k
    let B := earlier.value.1
    let U := earlier.value.2
    let Q := rationalJacobiRound B τ depth
    let L := workMatrixProduct Qᵀ B
    let C := workMatrixProduct L.value Q
    let V := workMatrixProduct U Q
    ⟨(C.value, V.value), earlier.steps + L.steps + C.steps + V.steps⟩

/-- This instrumented run reproduces the Jacobi output and charges all
scalar additions and multiplications in its dense matrix products.
Pivot search and rotation construction are outside this counter. -/
theorem workJacobiProducts_spec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ)
    (depth rounds : ℕ) :
    (workJacobiProducts A τ depth rounds).value = rationalJacobiEager A τ depth rounds ∧
      (workJacobiProducts A τ depth rounds).steps = 6 * m ^ 3 * rounds := by
  induction rounds with
  | zero => simp [workJacobiProducts, rationalJacobiEager]
  | succ rounds ih =>
    obtain ⟨hv, hs⟩ := ih
    constructor
    · simp only [workJacobiProducts, rationalJacobiEager, hv, (workMatrixProduct_spec _ _).1,
        materializeMatrix_eq]
    · simp only [workJacobiProducts, hs, (workMatrixProduct_spec _ _).2]
      ring

theorem jacobiProducts_polynomial {m K : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) :
    let τ : ℚ := 1 / (100 * (K : ℚ))
    let depth := dyadicCount (64 * (m : ℚ) / τ)
    let rounds := m ^ 2 * dyadicCount (4 / τ ^ 2)
    (workJacobiProducts A τ depth rounds).steps ≤ 6 * m ^ 3 * jacobiRoundsBound m K := by
  dsimp only
  rw [(workJacobiProducts_spec _ _ _ _).2]
  exact Nat.mul_le_mul_left _ (jacobiRounds_polynomial m K)

end LeanPapers.LowRankCuts
