import LeanPapers.LowRankCuts.Covariance
import LeanPapers.LowRankCuts.Rayleigh
import LeanPapers.LowRankCuts.WeakPrediction

/-!
The shared-suffix covariance is positive semidefinite, and its trace is at
most the squared norm of the residual. Both statements use the same uniform
normalization as the unfolding.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

theorem average_fintype_sum (f : I → Ω → ℝ) :
    average (fun z => ∑ i, f i z) = ∑ i, average (f i) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

theorem correlation_fintype_linear_right (f : Ω → ℝ) (a : I → ℝ) (g : I → Ω → ℝ) :
    correlation f (fun z => ∑ i, a i * g i z) = ∑ i, a i * correlation f (g i) := by
  unfold correlation
  simp_rw [Finset.mul_sum, mul_left_comm (f _) (a _)]
  rw [average_fintype_sum]
  simp_rw [average_const_mul]

def UniformON {X : Type*} [Fintype X] [DecidableEq I] (φ : I → X → ℝ) : Prop :=
  ∀ i j, correlation (φ i) (φ j) = if i = j then 1 else 0

def orthogonalExpansion (f : Ω → ℝ) (φ : I → Ω → ℝ) (z : Ω) : ℝ :=
  ∑ i, correlation f (φ i) * φ i z

theorem orthogonalExpansion_coordinate [DecidableEq I] (f : Ω → ℝ) (φ : I → Ω → ℝ)
    (hφ : UniformON φ) (i : I) :
    correlation (φ i) (orthogonalExpansion f φ) = correlation f (φ i) := by
  unfold orthogonalExpansion
  rw [correlation_fintype_linear_right]
  unfold UniformON at hφ
  simp [hφ, mul_ite]

theorem uniform_bessel [DecidableEq I] (f : Ω → ℝ) (φ : I → Ω → ℝ) (hφ : UniformON φ) :
    ∑ i, correlation f (φ i) ^ 2 ≤ l2Sq f := by
  let P := orthogonalExpansion f φ
  have hlin (v : Ω → ℝ) :
      correlation v P = ∑ i, correlation f (φ i) * correlation v (φ i) :=
    correlation_fintype_linear_right v (fun i => correlation f (φ i)) φ
  have hf : correlation f P = ∑ i, correlation f (φ i) ^ 2 := by
    rw [hlin]
    simp only [pow_two]
  have hP : l2Sq P = ∑ i, correlation f (φ i) ^ 2 := by
    change average (fun z => P z ^ 2) = _
    simp only [pow_two]
    change correlation P P = _
    rw [hlin]
    congr 1
    funext i
    rw [correlation_comm P, orthogonalExpansion_coordinate f φ hφ]
  have hnon := l2Sq_nonneg (fun z => f z - (1 : ℝ) * P z)
  rw [l2Sq_sub_scaled, hf, hP] at hnon
  linarith

variable {X Y : Type*} [Fintype X] [Fintype Y]

def covarianceMatrix (g : X × Y → ℝ) (φ : I → X → ℝ) : Matrix I I ℝ :=
  fun i j => covarianceEntry g (φ i) (φ j)

theorem covariance_quadratic (g : X × Y → ℝ) (φ : I → X → ℝ) (w : I → ℝ) :
    euclideanQuadratic (covarianceMatrix g φ) w =
      average (fun y => (∑ i, w i * projectedCoordinate g (φ i) y) ^ 2) := by
  unfold euclideanQuadratic covarianceMatrix covarianceEntry
  simp_rw [← average_mul_const, ← average_fintype_sum, pow_two, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  congr 1
  funext y
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem covariance_quadratic_nonneg (g : X × Y → ℝ) (φ : I → X → ℝ) (w : I → ℝ) :
    0 ≤ euclideanQuadratic (covarianceMatrix g φ) w := by
  rw [covariance_quadratic]
  exact average_nonneg (fun _ => sq_nonneg _)

theorem covariance_trace_le [DecidableEq I] (g : X × Y → ℝ)
    (φ : I → X → ℝ) (hφ : UniformON φ) :
    ∑ i, covarianceMatrix g φ i i ≤ l2Sq g := by
  unfold covarianceMatrix covarianceEntry l2Sq
  rw [← average_fintype_sum]
  let swap : X × Y ≃ Y × X := Equiv.prodComm _ _
  rw [← average_equiv swap.symm (fun p : X × Y => g p ^ 2), average_prod]
  apply average_mono
  intro y
  have h := uniform_bessel (fun x => g (x, y)) φ hφ
  simpa only [pow_two, correlation, projectedCoordinate, l2Sq] using h

end

end LeanPapers.LowRankCuts
