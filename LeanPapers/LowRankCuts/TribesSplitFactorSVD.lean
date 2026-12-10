import LeanPapers.LowRankCuts.TribesSplitFactorSpectrum
import Mathlib.Analysis.Matrix.Spectrum

/-! Matching orthonormal left and right directions for a split-block factor. -/

namespace LeanPapers.LowRankCuts

open Matrix Polynomial
open scoped Matrix RealInnerProductSpace
noncomputable section

/-- Ordering labels for the split factor: `true` selects the small direction. -/
def tribesSplitEigenvalue (a b : ℝ) (small : Bool) : ℝ :=
  if small then tribesSplitSquaredSmall a b else tribesSplitSquaredLarge a b

theorem tribesSplitFactor_svd {a b : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1/2) (hb₀ : 0 < b) (hb₁ : b ≤ 1/2) :
    ∃ (u v : Bool → Fin 2 → ℝ),
      (∀ i j, u i ⬝ᵥ u j = if i=j then (1:ℝ) else 0) ∧
      (∀ i j, v i ⬝ᵥ v j = if i=j then (1:ℝ) else 0) ∧
      (∀ i j, u i ⬝ᵥ (tribesSplitFactorMatrix a b *ᵥ v j) =
        if i=j then Real.sqrt (tribesSplitEigenvalue a b j) else 0) := by
  let M := tribesSplitFactorMatrix a b
  let G := Mᵀ*M
  let eig := tribesSplitEigenvalue a b
  have hG : G.IsHermitian := by
    simpa [G] using Matrix.isHermitian_conjTranspose_mul_self M
  have hGram : G.charpoly = (X-C (eig false))*(X-C (eig true)) :=
    tribesSplitFactorMatrix_gram_charpoly ha₀.le ha₁ hb₀.le hb₁
  have hbnd := tribesSplitSquared_bounds ha₀.le ha₁ hb₀.le hb₁
  dsimp only at hbnd
  have hp₀ := mul_pos ha₀ hb₀
  have hp₁ : a*b ≤ 1/4 := by
    calc
      _ ≤ (1/2:ℝ)*(1/2) := mul_le_mul ha₁ hb₁ hb₀.le (by norm_num)
      _ = _ := by norm_num
  have hpos (i : Bool) : 0 < eig i := by
    cases i
    · change 0 < tribesSplitSquaredLarge a b
      linarith only [hbnd.1,hp₁]
    · change 0 < tribesSplitSquaredSmall a b
      linarith only [hbnd.2.2.1,hp₀]
  have hsep : eig false ≠ eig true := by
    have hD : tribesSplitGramDet a b ≤ 1/16 := by
      unfold tribesSplitGramDet
      calc
        _ ≤ (1/4:ℝ)*(1/4) :=
          mul_le_mul (by nlinarith [sq_nonneg (a-1/2)])
            (by nlinarith [sq_nonneg (b-1/2)]) (by nlinarith) (by norm_num)
        _ = _ := by norm_num
    have hprod : eig false * eig true = tribesSplitGramDet a b :=
      tribesSplitSquared_mul ha₀.le ha₁ hb₀.le hb₁
    have hlarge : (3:ℝ)/8 ≤ eig false := by
      change (3:ℝ)/8 ≤ tribesSplitSquaredLarge a b
      linarith only [hbnd.1,hp₁]
    intro he
    rw [←he,←sq] at hprod
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (3:ℝ)/8) hlarge 2
    linarith only [hprod,h,hD]
  have heig : Function.Injective eig := by
    intro i j he
    cases i <;> cases j
    · rfl
    · exact (hsep he).elim
    · exact (hsep he.symm).elim
    · rfl
  have hpick (sign : Bool) : ∃ i, hG.eigenvalues i = eig sign := by
    have hs : eig sign ∈ G.charpoly.roots := by
      apply (Polynomial.mem_roots G.charpoly_monic.ne_zero).mpr
      rw [hGram]
      cases sign <;> simp [Polynomial.IsRoot]
    rw [hG.roots_charpoly_eq_eigenvalues] at hs
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hs
    exact ⟨i,hi⟩
  let idx (i : Bool) := (hpick i).choose
  have hidx (i) : hG.eigenvalues (idx i) = eig i := (hpick i).choose_spec
  have hidxInj : Function.Injective idx := by
    intro i j h
    apply heig
    rw [←hidx i,←hidx j,h]
  let v (i : Bool) : Fin 2 → ℝ := ⇑(hG.eigenvectorBasis (idx i))
  have hV (i j : Bool) : v i ⬝ᵥ v j = if i=j then (1:ℝ) else 0 := by
    have h := (orthonormal_iff_ite.mp hG.eigenvectorBasis.orthonormal) (idx i) (idx j)
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
    simpa only [star_trivial, hidxInj.eq_iff, v] using h
  have hEig (i) : G *ᵥ v i = eig i • v i := by
    simpa only [v,hidx] using hG.mulVec_eigenvectorBasis (idx i)
  have hMV (i j) : (M *ᵥ v i) ⬝ᵥ (M *ᵥ v j) = if i=j then eig j else 0 := by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,←Matrix.dotProduct_mulVec,hEig,
      dotProduct_smul,hV]
    by_cases h : i=j <;> simp [h]
  let u (i : Bool) := (Real.sqrt (eig i))⁻¹ • (M *ᵥ v i)
  have hS (i) : Real.sqrt (eig i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
  refine ⟨u,v,?_,hV,?_⟩
  · intro i j
    dsimp only [u]
    rw [smul_dotProduct,dotProduct_smul,hMV]
    by_cases he : i=j
    · subst j
      simp only [if_true,smul_eq_mul]
      field_simp [hS i]
      nlinarith only [Real.sq_sqrt (hpos i).le]
    · simp [he]
  · intro i j
    change u i ⬝ᵥ (M *ᵥ v j) = _
    dsimp only [u]
    rw [smul_dotProduct,hMV]
    by_cases he : i=j
    · subst j
      simp only [if_true,smul_eq_mul]
      field_simp [hS i]
      nlinarith only [Real.sq_sqrt (hpos i).le]
    · simp [he]

end
end LeanPapers.LowRankCuts
