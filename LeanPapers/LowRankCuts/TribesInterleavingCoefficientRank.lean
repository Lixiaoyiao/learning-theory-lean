import LeanPapers.LowRankCuts.TribesInterleavingWeights
import LeanPapers.LowRankCuts.TribesSplitFactorSVD
import LeanPapers.LowRankCuts.EuclideanMatrixRankTail

/-! Exact tensor coefficient model and the F.1 squared rank-tail bound in these coordinates. -/

namespace LeanPapers.LowRankCuts

open Matrix
open scoped BigOperators Matrix Classical
noncomputable section

/-- Coefficient matrix in the tensor of the local orthonormal bases.
An unsplit block contributes the scalar `sqrt (1-p)`. -/
def tribesInterleavedCoefficientMatrix {I : Type*} [Fintype I] (split : Finset I)
    (a b : I → ℝ) (p : ℝ) : Matrix (split → Fin 2) (split → Fin 2) ℝ :=
  fun x y => (Real.sqrt (1-p))^(Fintype.card I-split.card) *
    ∏ i : split, tribesSplitFactorMatrix (a i) (b i) (x i) (y i)

private theorem tensor_vector_dot {K : Type*} [Fintype K] [DecidableEq K] (u v : K → Fin 2 → ℝ) :
    (fun x : K → Fin 2 => ∏ i, u i (x i)) ⬝ᵥ (fun y : K → Fin 2 => ∏ i, v i (y i)) =
      ∏ i, u i ⬝ᵥ v i := by
  unfold dotProduct
  rw [Fintype.prod_sum (fun i k => u i k * v i k)]
  exact Finset.sum_congr rfl (fun x _ => Finset.prod_mul_distrib.symm)

private theorem tensor_matrix_pairing {K : Type*} [Fintype K] [DecidableEq K]
    (M : K → Matrix (Fin 2) (Fin 2) ℝ) (u v : K → Fin 2 → ℝ) (s : ℝ) :
    (fun x : K → Fin 2 => ∏ i, u i (x i)) ⬝ᵥ
      ((fun x y : K → Fin 2 => s*∏ i, M i (x i) (y i)) *ᵥ
        (fun y : K → Fin 2 => ∏ i, v i (y i))) =
      s * ∏ i, u i ⬝ᵥ (M i *ᵥ v i) := by
  have h (x : K → Fin 2) :
      ∑ y : K → Fin 2, (s*∏ i, M i (x i) (y i))*(∏ i, v i (y i)) =
        s*∏ i, (M i *ᵥ v i) (x i) := by
    simp only [Matrix.mulVec, dotProduct, mul_assoc, ←Finset.prod_mul_distrib, ←Finset.mul_sum]
    rw [Fintype.prod_sum (fun i k => M i (x i) k*v i k)]
  calc
    _ = s*∑ x : K → Fin 2, (∏ i, u i (x i))*(∏ i, (M i *ᵥ v i) (x i)) := by
      change (∑ x : K → Fin 2, (∏ i, u i (x i)) *
        (∑ y : K → Fin 2, (s*∏ i, M i (x i) (y i))*(∏ i, v i (y i)))) = _
      rw [Finset.mul_sum Finset.univ (fun x : K → Fin 2 =>
        (∏ i, u i (x i))*(∏ i, (M i *ᵥ v i) (x i))) s]
      apply Finset.sum_congr rfl
      intro x _
      rw [h]
      ring
    _ = _ := by
      congr 1
      exact tensor_vector_dot u (fun i => M i *ᵥ v i)

/-- Rank-tail theorem for the actual tensor coefficient matrix of the split
factors and the unsplit scalar factors. -/
theorem tribesInterleavedCoefficientMatrix_rank_tail {I : Type*} [Fintype I]
    (split : Finset I) (j : ℕ) (a b : I → ℝ) {p C : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1/4) (hC : (Fintype.card I:ℝ)*p ≤ C)
    (hprob : ∀ i ∈ split, 0 < a i ∧ a i ≤ 1/2 ∧ 0 < b i ∧ b i ≤ 1/2 ∧ a i*b i = p)
    (A : Matrix (split → Fin 2) (split → Fin 2) ℝ) :
    Real.exp (-11*C)*(p/4)^j*((split.card.choose j:ℝ)-(cutRank A:ℝ)) ≤
      ∑ x, ∑ y, (tribesInterleavedCoefficientMatrix split a b p x y-A x y)^2 := by
  let J := ↥(split.powersetCard j)
  let tag (S : J) (i : split) : Bool := decide (i.val ∈ S.val)
  let Q := (Real.sqrt (1-p))^(Fintype.card I-split.card)
  let δ := Real.exp (-11*C)*(p/4)^j
  have hδ : 0 < δ := by unfold δ; positivity
  have hInj : Function.Injective tag := by
    intro S T h
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ split
    · have hd := congrFun h ⟨i,hi⟩
      simpa [tag] using hd
    · have hS := (Finset.mem_powersetCard.mp S.property).1
      have hT := (Finset.mem_powersetCard.mp T.property).1
      simp only [show i ∉ S.val from fun him => hi (hS him),
        show i ∉ T.val from fun him => hi (hT him)]
  have hloc (i : split) := tribesSplitFactor_svd
    (hprob i.val i.property).1 (hprob i.val i.property).2.1
    (hprob i.val i.property).2.2.1 (hprob i.val i.property).2.2.2.1
  choose u v hu hv hdiag using hloc
  let U (S : J) (x : split → Fin 2) := ∏ i, u i (tag S i) (x i)
  let V (S : J) (x : split → Fin 2) := ∏ i, v i (tag S i) (x i)
  let σ (S : J) : ℝ := Q*∏ i : split, Real.sqrt (tribesSplitEigenvalue (a i) (b i) (tag S i))
  have hTag (S T : J) (hne : S ≠ T) : ∃ i, tag S i ≠ tag T i := by
    by_contra! h
    exact hne (hInj (funext h))
  have hU (S T : J) : U S ⬝ᵥ U T = if S=T then (1:ℝ) else 0 := by
    unfold U
    rw [tensor_vector_dot]
    simp_rw [hu]
    by_cases h : S=T
    · subst T
      simp
    · obtain ⟨i,hi⟩ := hTag S T h
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hV (S T : J) : V S ⬝ᵥ V T = if S=T then (1:ℝ) else 0 := by
    unfold V
    rw [tensor_vector_dot]
    simp_rw [hv]
    by_cases h : S=T
    · subst T
      simp
    · obtain ⟨i,hi⟩ := hTag S T h
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hD (S T : J) : U S ⬝ᵥ (tribesInterleavedCoefficientMatrix split a b p *ᵥ V T) =
      if S=T then σ S else 0 := by
    unfold U V tribesInterleavedCoefficientMatrix
    rw [tensor_matrix_pairing]
    simp_rw [hdiag]
    by_cases h : S=T
    · subst T
      simp [σ,Q]
    · obtain ⟨i,hi⟩ := hTag S T h
      rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),mul_zero]
  have hPos (i : split) (e : Bool) : 0 ≤ tribesSplitEigenvalue (a i) (b i) e := by
    obtain ⟨ha,ha',hb,hb',he⟩ := hprob i.val i.property
    have h := tribesSplitSquared_bounds ha.le ha' hb.le hb'
    dsimp only at h
    rw [he] at h
    cases e
    · change 0 ≤ tribesSplitSquaredLarge (a i) (b i)
      linarith only [h.1,hp₁]
    · change 0 ≤ tribesSplitSquaredSmall (a i) (b i)
      linarith only [h.2.2.1,hp₀]
  have hσ (S : J) : Real.sqrt δ ≤ |σ S| := by
    have hb := (tribesInterleavingLayerWeight_lower split j a b hp₀.le hp₁ hC
      (fun i hi => let h := hprob i hi; ⟨h.1.le,h.2.1,h.2.2.1.le,h.2.2.2⟩)).2 S.val S.property
    have hsqQ : Q^2 = (1-p)^(Fintype.card I-split.card) := by
      unfold Q
      rw [← pow_mul, Nat.mul_comm (Fintype.card I-split.card) 2, pow_mul,
        Real.sq_sqrt (by linarith only [hp₁])]
    have hsq : (σ S)^2 = tribesInterleavingWeight split S.val a b p := by
      unfold σ tribesInterleavingWeight
      rw [mul_pow,hsqQ,←Finset.prod_pow]
      simp_rw [Real.sq_sqrt (hPos _ _)]
      congr 1
      rw [←Finset.attach_eq_univ,←Finset.prod_attach split]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i.val ∈ S.val <;> simp [tribesSplitEigenvalue,tag,hi]
    have hsδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (abs_nonneg _)
    rw [sq_abs,hsδ,hsq]
    exact hb
  have hR := euclidean_matrix_rank_tail (tribesInterleavedCoefficientMatrix split a b p) A U V
    hU hV σ (Real.sqrt_pos.mpr hδ) hσ hD
  simpa only [Real.sq_sqrt hδ.le, J, Fintype.card_coe, Finset.card_powersetCard, δ] using hR

end
end LeanPapers.LowRankCuts
