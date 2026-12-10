import LeanPapers.LowRankCuts.CutLoss

/-! Orthonormal basis extension from one Boolean coordinate to the next. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

def bitBasis (i x : Bool) : ℝ := if i then bitValue x else 1

theorem bitBasis_orthonormal : UniformON bitBasis := by
  intro i j
  cases i <;> cases j <;> norm_num [correlation, average, bitBasis, bitValue, Fintype.sum_bool]

theorem bitBasis_kernel (a b : Bool) :
    (∑ i, bitBasis i a * bitBasis i b) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [bitBasis, bitValue, Fintype.sum_bool]

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

def tensorFamily (f : I → X → ℝ) (g : J → Y → ℝ) (i : I × J) (z : X × Y) : ℝ :=
  f i.1 z.1 * g i.2 z.2

omit [Fintype I] [Fintype J] in
theorem tensorFamily_orthonormal [DecidableEq I] [DecidableEq J]
    (f : I → X → ℝ) (g : J → Y → ℝ) (hf : UniformON f) (hg : UniformON g) :
    UniformON (tensorFamily f g) := by
  intro i j
  have h : correlation (tensorFamily f g i) (tensorFamily f g j) =
      correlation (f i.1) (f j.1) * correlation (g i.2) (g j.2) := by
    unfold correlation
    rw [← average_prod_mul (fun x => f i.1 x * f j.1 x) (fun y => g i.2 y * g j.2 y)]
    congr 1
    funext z
    unfold tensorFamily
    ring
  rw [h, hf i.1 j.1, hg i.2 j.2]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

def rowProjection (φ : I → X → ℝ) (g : X × Y → ℝ) (z : X × Y) : ℝ :=
  ∑ i, projectedCoordinate g (φ i) z.2 * φ i z.1

omit [Fintype Y] in
/-- Extending the retained prefix basis by the two bit coordinates preserves
the old projection on each slice of the newly adjoined bit. -/
theorem tensor_bit_projection (φ : I → X → ℝ)
    (g : (X × Bool) × Y → ℝ) (x : X) (b : Bool) (y : Y) :
    rowProjection (tensorFamily φ bitBasis) g ((x, b), y) =
      rowProjection φ (fun p : X × Y => g ((p.1, b), p.2)) (x, y) := by
  unfold rowProjection
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (projectedCoordinate (fun p : X × Y => g ((p.1, b), p.2)) (φ i) y) (φ i x)]
  let h (p : X × Bool) := g (p, y) * φ i p.1
  have hr (k : Bool) :
      projectedCoordinate g (tensorFamily φ bitBasis (i, k)) y *
          tensorFamily φ bitBasis (i, k) (x, b) =
        φ i x * average (fun p : X × Bool => h p * (bitBasis k p.2 * bitBasis k b)) := by
    unfold projectedCoordinate tensorFamily
    rw [← average_const_mul, ← average_mul_const]
    congr 1
    funext p
    unfold h
    ring
  simp_rw [hr, ← Finset.mul_sum, ← average_fintype_sum]
  congr 1
  have hk (p : X × Bool) :
      (∑ k, h p * (bitBasis k p.2 * bitBasis k b)) =
        h p * (if p.2 = b then 2 else 0) := by
    rw [← Finset.mul_sum, bitBasis_kernel]
  simp_rw [hk]
  rw [average_prod]
  unfold projectedCoordinate
  congr 1
  funext z
  cases b <;> norm_num [average, h, Fintype.sum_bool] <;> ring

def rotationFamily (φ : I → X → ℝ) (Q : Matrix I J ℝ) (j : J) (x : X) : ℝ :=
  ∑ i, Q i j * φ i x

omit [Fintype Y] [Fintype J] in
theorem rotated_family_orthonormal [DecidableEq I] [DecidableEq J]
    (φ : I → X → ℝ) (hφ : UniformON φ) (Q : Matrix I J ℝ)
    (hQ : ∀ j k, (∑ i, Q i j * Q i k) = if j = k then 1 else 0) :
    UniformON (rotationFamily φ Q) := by
  have hcoord (i : I) (k : J) : correlation (φ i) (rotationFamily φ Q k) = Q i k := by
    unfold rotationFamily
    rw [correlation_fintype_linear_right]
    unfold UniformON at hφ
    simp [hφ, mul_ite]
  intro j k
  rw [correlation_comm]
  change correlation (rotationFamily φ Q k) (fun x => ∑ i, Q i j * φ i x) = _
  rw [correlation_fintype_linear_right]
  simp_rw [correlation_comm (rotationFamily φ Q k), hcoord]
  exact hQ j k

omit [Fintype Y] [Fintype J] in
theorem square_rotation_preserves_projection [DecidableEq I]
    (φ : I → X → ℝ) (Q : Matrix I I ℝ)
    (hQ : ∀ i k, (∑ j, Q i j * Q k j) = if i = k then 1 else 0)
    (g : X × Y → ℝ) (x : X) (y : Y) :
    rowProjection (rotationFamily φ Q) g (x, y) = rowProjection φ g (x, y) := by
  let a (i : I) := projectedCoordinate g (φ i) y
  have hcoord (j : I) :
      projectedCoordinate g (rotationFamily φ Q j) y = ∑ i, Q i j * a i :=
    correlation_fintype_linear_right (fun x => g (x, y)) (fun i => Q i j) φ
  unfold rowProjection
  simp_rw [hcoord, rotationFamily]
  calc
    _ = ∑ j : I, ∑ i : I, ∑ k : I, Q i j * Q k j * (a i * φ k x) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i : I, ∑ k : I, (∑ j : I, Q i j * Q k j) * (a i * φ k x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = _ := by simp [hQ, ite_mul, a]

def retainedProjection [DecidableEq I] (φ : I → X → ℝ)
    (g : X × Y → ℝ) (retain : Finset I) (z : X × Y) : ℝ :=
  ∑ i, (if i ∈ retain then projectedCoordinate g (φ i) z.2 else 0) * φ i z.1

omit [Fintype Y] in
theorem projection_diff_is_discarded [DecidableEq I] (φ : I → X → ℝ)
    (g : X × Y → ℝ) (retain : Finset I) (z : X × Y) :
    rowProjection φ g z - retainedProjection φ g retain z = discardedComponent g φ retain z := by
  unfold rowProjection retainedProjection discardedComponent
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ retain <;> simp [h]

end

end LeanPapers.LowRankCuts
