import LeanPapers.LowRankCuts.OrthonormalLayerRankTail

/-! Squared Frobenius rank-tail inequality in unnormalized coordinates. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix BigOperators Classical
noncomputable section

theorem euclidean_matrix_rank_tail {U J : Type*}
    [Fintype U] [DecidableEq U] [Nonempty U] [Fintype J] [DecidableEq J]
    (M A : Matrix U U ℝ) (u v : J → U → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i=j then (1:ℝ) else 0)
    (hv : ∀ i j, v i ⬝ᵥ v j = if i=j then (1:ℝ) else 0)
    (σ : J → ℝ) {s : ℝ} (hs : 0 < s) (hσ : ∀ i, s ≤ |σ i|)
    (hdiag : ∀ i j, u i ⬝ᵥ (M *ᵥ v j) = if i=j then σ i else 0) :
    s^2*((Fintype.card J:ℝ)-(cutRank A:ℝ)) ≤ ∑ x, ∑ y, (M x y-A x y)^2 := by
  let N : ℝ := Fintype.card U
  let r := Real.sqrt N
  let u' (i : J) (x : U) := r*u i x
  let v' (i : J) (x : U) := r*v i x
  let f (z : U × U) := N*M z.1 z.2
  let A' : Matrix U U ℝ := N • A
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := U))
  have hr : r^2 = N := Real.sq_sqrt hN.le
  have hNorm (b : J → U → ℝ)
      (hb : ∀ i j, b i ⬝ᵥ b j = if i=j then (1:ℝ) else 0) :
      UniformON (fun i x => r*b i x) := by
    intro i j
    have hm (x : U) : (r*b i x)*(r*b j x) = N*(b i x*b j x) := by
      rw [←hr]
      ring
    unfold correlation average
    simp_rw [hm,←Finset.mul_sum]
    change N⁻¹*(N*(b i ⬝ᵥ b j)) = _
    rw [←mul_assoc,inv_mul_cancel₀ hN.ne',one_mul,hb]
  have hScale : (N*N)⁻¹ * (N*N) = 1 := inv_mul_cancel₀ (mul_ne_zero hN.ne' hN.ne')
  have hCoeff (i j : J) : coefficientMatrix f u' v' i j = if i=j then σ i else 0 := by
    have he (x y : U) : f (x,y)*(u' i x*v' j y) = (N*N)*(u i x*(M x y*v j y)) := by
      unfold f u' v'
      calc
        _ = N*r^2*(u i x*(M x y*v j y)) := by ring
        _ = _ := by rw [hr]
    unfold coefficientMatrix correlation average
    rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
    simp_rw [he,←Finset.mul_sum]
    change (N*N)⁻¹*((N*N)*(∑ x,u i x*(∑ y,M x y*v j y))) = _
    rw [←mul_assoc,hScale,one_mul,←hdiag]
    rfl
  have hRank : cutRank A' ≤ cutRank A := by
    have he : (N • (1 : Matrix U U ℝ))*A = A' := by simp [A']
    rw [←he]
    exact Matrix.rank_mul_le_right _ _
  have hErr : l2Sq (fun z => f z-A' z.1 z.2) = ∑ x, ∑ y, (M x y-A x y)^2 := by
    have he (x y : U) : (f (x,y)-A' x y)^2 = (N*N)*(M x y-A x y)^2 := by
      change (N*M x y-N*A x y)^2 = _
      ring
    unfold l2Sq average
    rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
    simp_rw [he,←Finset.mul_sum]
    change (N*N)⁻¹*((N*N)*(∑ x, ∑ y, (M x y-A x y)^2)) = _
    rw [←mul_assoc,hScale,one_mul]
  calc
    _ ≤ s^2*((Fintype.card J:ℝ)-(cutRank A':ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hRank) _) (sq_nonneg _)
    _ ≤ _ := (orthonormal_layer_rank_tail f A' u' v' (hNorm u hu) (hNorm v hv) σ hs hσ hCoeff).trans_eq hErr

end
end LeanPapers.LowRankCuts
