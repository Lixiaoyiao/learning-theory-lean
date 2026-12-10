import Mathlib.Analysis.Matrix.Spectrum
import LeanPapers.LowRankCuts.PrefixGeometry

/-! An exact real spectral step for the finite-probability model. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def symmetricRotation {A : Matrix I I ℝ} (hA : A.IsHermitian) : Matrix I I ℝ :=
  hA.eigenvectorUnitary

theorem symmetricRotation_orthogonal {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    let Q := symmetricRotation hA
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  constructor
  · simpa [symmetricRotation, Matrix.star_eq_conjTranspose, Matrix.conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  · simpa [symmetricRotation, Matrix.star_eq_conjTranspose, Matrix.conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary

theorem symmetricRotation_conjugation {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    let Q := symmetricRotation hA
    Qᵀ * A * Q = Matrix.diagonal hA.eigenvalues := by
  simpa [symmetricRotation, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose] using hA.conjStarAlgAut_star_eigenvectorUnitary

theorem orthogonal_columns (Q : Matrix I I ℝ) (h : Qᵀ * Q = 1) (i j : I) :
    (∑ k, Q k i * Q k j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M : Matrix I I ℝ => M i j) h

theorem orthogonal_rows (Q : Matrix I I ℝ) (h : Q * Qᵀ = 1) (i j : I) :
    (∑ k, Q i k * Q j k) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M : Matrix I I ℝ => M i j) h

theorem orthogonal_transform_sq (Q : Matrix I I ℝ) (hQ : Q * Qᵀ = 1) (f : I → ℝ) :
    ∑ j, (∑ i, f i * Q i j) ^ 2 = ∑ i, f i ^ 2 := by
  calc
    _ = ∑ j : I, ∑ i : I, ∑ k : I, (Q i j * Q k j) * (f i * f k) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i : I, ∑ k : I, (∑ j, Q i j * Q k j) * (f i * f k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = _ := by simp [orthogonal_rows Q hQ, ite_mul, pow_two]

theorem frobenius_mul_orthogonal (A Q : Matrix I I ℝ) (hQ : Q * Qᵀ = 1) :
    frobenius (A * Q) = frobenius A := by
  unfold frobenius frobeniusSquared
  congr 1
  simp_rw [Fintype.sum_prod_type, Matrix.mul_apply, orthogonal_transform_sq Q hQ]

omit [DecidableEq I] in
theorem frobenius_transpose (A : Matrix I I ℝ) : frobenius Aᵀ = frobenius A := by
  unfold frobenius frobeniusSquared
  congr 1
  rw [← (Equiv.prodComm I I).sum_comp (fun p => A p.1 p.2 ^ 2)]
  rfl

theorem frobenius_orthogonal_conjugation (A Q : Matrix I I ℝ) (hQ : Q * Qᵀ = 1) :
    frobenius (Qᵀ * A * Q) = frobenius A := by
  rw [frobenius_mul_orthogonal _ _ hQ, ← frobenius_transpose (Qᵀ * A),
    Matrix.transpose_mul, Matrix.transpose_transpose, frobenius_mul_orthogonal _ _ hQ,
    frobenius_transpose]

omit [DecidableEq I] in
theorem frobenius_neg (A : Matrix I I ℝ) : frobenius (-A) = frobenius A := by
  simp [frobenius, frobeniusSquared]

omit [DecidableEq I] in
theorem covariance_rotatedFamily {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X × Y → ℝ) (φ : I → X → ℝ) (Q : Matrix I I ℝ) :
    covarianceMatrix g (rotationFamily φ Q) = Qᵀ * covarianceMatrix g φ * Q := by
  have h (j : I) (y : Y) : projectedCoordinate g (rotationFamily φ Q j) y =
      ∑ i, Q i j * projectedCoordinate g (φ i) y :=
    correlation_fintype_linear_right (fun x => g (x, y)) (fun i => Q i j) φ
  ext i j
  unfold covarianceMatrix covarianceEntry
  simp_rw [h]
  simp_rw [Finset.sum_mul_sum, average_fintype_sum, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = average (fun y => (Q q i * (projectedCoordinate g (φ q) y *
      projectedCoordinate g (φ p) y)) * Q p j) := by
      congr 1
      funext y
      ring
    _ = _ := by rw [average_mul_const, average_const_mul]

end

end LeanPapers.LowRankCuts
