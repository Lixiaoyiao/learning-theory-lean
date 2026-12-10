import LeanPapers.LowRankCuts.RankPairing
import LeanPapers.LowRankCuts.PrefixGeometry

/-! A finite squared-error bound from a diagonal layer of orthonormal coordinates. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix BigOperators Classical
noncomputable section

private theorem identity_rank_tail {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : Matrix J J ℝ) :
    (Fintype.card J : ℝ)-(cutRank A:ℝ) ≤
      ∑ i, ∑ j, ((if i=j then (1:ℝ) else 0)-A i j)^2 := by
  let N : ℝ := Fintype.card J
  let d (z : J × J) : ℝ := if z.1=z.2 then 1 else 0
  let a (z : J × J) : ℝ := A z.1 z.2
  let μ := N⁻¹ * Real.sqrt (cutRank A:ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := J))
  have hp (u : J → ℝ) (y : J) : projectedCoordinate d u y = N⁻¹*u y := by
    unfold projectedCoordinate d average
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, N]
  have hu (u : J → ℝ) (hu : l2Sq u = 1) : l2Norm (projectedCoordinate d u) ≤ N⁻¹ := by
    unfold l2Norm l2Sq
    simp_rw [hp,mul_pow,average_const_mul]
    change Real.sqrt (N⁻¹^2*l2Sq u) ≤ N⁻¹
    rw [hu,mul_one,Real.sqrt_sq (inv_nonneg.mpr hN.le)]
  have hd : l2Sq d = N⁻¹ := by
    unfold l2Sq
    rw [average_prod]
    have hrow (x : J) : average (fun y => d (x,y)^2) = N⁻¹ := by
      simp only [d, average, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_one, N]
    simp_rw [hrow]
    exact average_const _
  have hc : correlation d a ≤ μ*l2Norm a :=
    (le_abs_self _).trans (rank_pairing_le d A (inv_nonneg.mpr hN.le) hu)
  have he : l2Sq (fun z => d z-a z) = l2Sq d + l2Sq a - 2*correlation d a := by
    have h (z : J × J) : (d z-a z)^2 = d z^2 + a z^2 - 2*(d z*a z) := by ring
    simp only [l2Sq, correlation, h, average_sub, average_add, average_const_mul]
  have hμ : μ^2 = N⁻¹^2*(cutRank A:ℝ) := by
    unfold μ
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hb : N⁻¹ - N⁻¹^2*(cutRank A:ℝ) ≤ l2Sq (fun z => d z-a z) := by
    rw [← hμ,he,hd,← l2Norm_sq]
    nlinarith only [hc,sq_nonneg (l2Norm a-μ)]
  have hsum : l2Sq (fun z => d z-a z) =
      N⁻¹^2 *(∑ i, ∑ j, (d (i,j)-a (i,j))^2) := by
    unfold l2Sq average N
    rw [Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,pow_two]
  have hnorm : N⁻¹ = N⁻¹^2*N := by field_simp [hN.ne']
  have hb' : N⁻¹^2*(N-(cutRank A:ℝ)) ≤ N⁻¹^2*(∑ i, ∑ j, (d (i,j)-a (i,j))^2) := by
    rw [hsum] at hb
    rw [mul_sub,← hnorm]
    exact hb
  exact le_of_mul_le_mul_left hb' (by positivity)

theorem diagonal_rank_tail {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ)
    (σ : J → ℝ) {s : ℝ} (hs : 0 < s) (hσ : ∀ i, s ≤ |σ i|) :
    s^2*((Fintype.card J:ℝ)-(cutRank A:ℝ)) ≤
      ∑ i, ∑ j, ((if i=j then σ i else 0)-A i j)^2 := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simpa using mul_nonneg (sq_nonneg s) (Nat.cast_nonneg (cutRank A))
  let W : Matrix J J ℝ := Matrix.diagonal (fun j => (σ j)⁻¹)
  let B := A*W
  have hB (i j) : B i j = A i j*(σ j)⁻¹ := by simp [B,W]
  have hBR : cutRank B ≤ cutRank A := Matrix.rank_mul_le_left _ _
  have hne (j) : σ j ≠ 0 := abs_pos.mp (hs.trans_le (hσ j))
  have hEq (i j) :
      ((if i=j then 1 else 0)-B i j)*(σ j) = (if i=j then σ i else 0)-A i j := by
    rw [hB,sub_mul,mul_assoc,inv_mul_cancel₀ (hne j),mul_one]
    by_cases h : i=j <;> simp [h]
  have hTerm (i j) :
      s^2*((if i=j then (1:ℝ) else 0)-B i j)^2 ≤ ((if i=j then σ i else 0)-A i j)^2 := by
    rw [← hEq,mul_pow,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs (σ j)]
    exact pow_le_pow_left₀ hs.le (hσ j) 2
  calc
    _ ≤ s^2*((Fintype.card J:ℝ)-(cutRank B:ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hBR) _) (sq_nonneg _)
    _ ≤ s^2*(∑ i,∑ j,((if i=j then (1:ℝ) else 0)-B i j)^2) :=
      mul_le_mul_of_nonneg_left (identity_rank_tail B) (sq_nonneg _)
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hTerm i j))

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq J]

/-- Correlations in the tensor of two orthonormal families. -/
def coefficientMatrix (f : X × Y → ℝ) (u : J → X → ℝ) (v : J → Y → ℝ) : Matrix J J ℝ :=
  fun i j => correlation f (fun z => u i z.1 * v j z.2)

omit [DecidableEq J] in
private theorem coefficientMatrix_rank (A : Matrix X Y ℝ) (u : J → X → ℝ) (v : J → Y → ℝ) :
    cutRank (coefficientMatrix (fun z : X × Y => A z.1 z.2) u v) ≤ cutRank A := by
  let U : Matrix J X ℝ := fun i x => (Fintype.card X:ℝ)⁻¹*u i x
  let V : Matrix Y J ℝ := fun y j => (Fintype.card Y:ℝ)⁻¹*v j y
  have hEq : coefficientMatrix (fun z : X × Y => A z.1 z.2) u v = U*(A*V) := by
    ext i j
    unfold coefficientMatrix correlation
    rw [average_prod]
    simp only [average, Matrix.mul_apply, U, V, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hEq]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- A diagonal family of correlations with magnitude at least `s` forces
squared error `s² * (layer size - rank)`. The families may be incomplete. -/
theorem orthonormal_layer_rank_tail (f : X × Y → ℝ) (A : Matrix X Y ℝ)
    (u : J → X → ℝ) (v : J → Y → ℝ) (hu : UniformON u) (hv : UniformON v)
    (σ : J → ℝ) {s : ℝ} (hs : 0 < s) (hσ : ∀ i, s ≤ |σ i|)
    (hdiag : ∀ i j, coefficientMatrix f u v i j = if i=j then σ i else 0) :
    s^2*((Fintype.card J:ℝ)-(cutRank A:ℝ)) ≤ l2Sq (fun z => f z-A z.1 z.2) := by
  let B := coefficientMatrix (fun z : X × Y => A z.1 z.2) u v
  have hBR := coefficientMatrix_rank A u v
  have hb (i j) :
      (if i=j then σ i else 0)-B i j = correlation (fun z => f z-A z.1 z.2) (tensorFamily u v (i,j)) := by
    rw [←hdiag]
    simp only [B,coefficientMatrix,correlation,tensorFamily,sub_mul,average_sub]
  calc
    _ ≤ s^2*((Fintype.card J:ℝ)-(cutRank B:ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hBR) _) (sq_nonneg _)
    _ ≤ ∑ i, ∑ j, ((if i=j then σ i else 0)-B i j)^2 :=
      diagonal_rank_tail B σ hs hσ
    _ ≤ _ := by
      simp_rw [hb]
      let E := fun p : J × J => correlation (fun z => f z-A z.1 z.2) (tensorFamily u v p)^2
      change (∑ i, ∑ j, E (i,j)) ≤ _
      rw [← Fintype.sum_prod_type E]
      exact uniform_bessel _ _ (tensorFamily_orthonormal u v hu hv)

end
end LeanPapers.LowRankCuts
