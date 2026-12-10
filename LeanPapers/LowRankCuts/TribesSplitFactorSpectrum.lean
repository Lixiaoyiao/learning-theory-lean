import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Spectral estimates for one split block in the interleaving argument of F.1. -/

namespace LeanPapers.LowRankCuts

open Matrix Polynomial
open scoped Matrix
noncomputable section

/-- Coefficient matrix of `1 - A * B` in the constant and normalized
centered indicator bases, for activation probabilities `a` and `b`. -/
def tribesSplitFactorMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := Real.sqrt (a*(1-a))
  let v := Real.sqrt (b*(1-b))
  !![1-a*b, -a*v; -b*u, -(u*v)]

/-- Determinant of the Gram matrix of a split block. -/
def tribesSplitGramDet (a b : ℝ) : ℝ := a*(1-a)*(b*(1-b))

/-- Constant and centered-indicator coordinates on one side of a split. -/
def tribesSplitCoordinates (a u : ℝ) : Fin 2 → ℝ :=
  ![1,(u-a)/Real.sqrt (a*(1-a))]

theorem tribesSplitFactorMatrix_representation {a b : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1) (A B : ℝ) :
    (∑ i, ∑ j, tribesSplitCoordinates a A i * tribesSplitFactorMatrix a b i j *
      tribesSplitCoordinates b B j) = 1-A*B := by
  have ha := (Real.sqrt_pos.mpr (mul_pos ha₀ (sub_pos.mpr ha₁))).ne'
  have hb := (Real.sqrt_pos.mpr (mul_pos hb₀ (sub_pos.mpr hb₁))).ne'
  simp only [Fin.sum_univ_two, tribesSplitCoordinates, tribesSplitFactorMatrix]
  change 1*(1-a*b)*1 + 1*(-a*Real.sqrt (b*(1-b)))*((B-b)/Real.sqrt (b*(1-b))) +
    (((A-a)/Real.sqrt (a*(1-a)))*(-b*Real.sqrt (a*(1-a)))*1 +
      ((A-a)/Real.sqrt (a*(1-a)))*(-(Real.sqrt (a*(1-a))*Real.sqrt (b*(1-b))))*
        ((B-b)/Real.sqrt (b*(1-b)))) = _
  field_simp [ha,hb]
  ring

theorem tribesSplitFactorMatrix_det (a b : ℝ) :
    (tribesSplitFactorMatrix a b).det =
      -(Real.sqrt (a*(1-a))*Real.sqrt (b*(1-b))) := by
  simp only [tribesSplitFactorMatrix, Matrix.det_fin_two_of]
  ring

theorem tribesSplitFactorMatrix_gram_det {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    ((tribesSplitFactorMatrix a b).transpose * tribesSplitFactorMatrix a b).det =
      tribesSplitGramDet a b := by
  rw [Matrix.det_mul,Matrix.det_transpose,tribesSplitFactorMatrix_det,← sq, neg_sq, mul_pow,
    Real.sq_sqrt (mul_nonneg ha₀ (sub_nonneg.mpr ha₁)),
    Real.sq_sqrt (mul_nonneg hb₀ (sub_nonneg.mpr hb₁))]
  rfl

theorem tribesSplitFactorMatrix_gram_trace {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    ((tribesSplitFactorMatrix a b).transpose * tribesSplitFactorMatrix a b).trace = 1-a*b := by
  let u := Real.sqrt (a*(1-a))
  let v := Real.sqrt (b*(1-b))
  have hu : u^2 = a*(1-a) := Real.sq_sqrt (mul_nonneg ha₀ (sub_nonneg.mpr ha₁))
  have hv : v^2 = b*(1-b) := Real.sq_sqrt (mul_nonneg hb₀ (sub_nonneg.mpr hb₁))
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    tribesSplitFactorMatrix]
  change (1-a*b)*(1-a*b) + (-b*u)*(-b*u) + ((-a*v)*(-a*v) + (-(u*v))*(-(u*v))) = _
  calc
    _ = (1-a*b)^2 + b^2*u^2 + a^2*v^2 + u^2*v^2 := by ring
    _ = _ := by rw [hu,hv]; ring

private def splitDiscriminant (a b : ℝ) : ℝ := (1-a*b)^2 - 4*tribesSplitGramDet a b

/-- The larger squared singular value of a split factor. -/
def tribesSplitSquaredLarge (a b : ℝ) : ℝ :=
  ((1-a*b) + Real.sqrt (splitDiscriminant a b))/2

/-- The smaller squared singular value of a split factor. -/
def tribesSplitSquaredSmall (a b : ℝ) : ℝ :=
  ((1-a*b) - Real.sqrt (splitDiscriminant a b))/2

private theorem splitDiscriminant_nonneg {a b : ℝ}
    (_ha₀ : 0 ≤ a) (ha₁ : a ≤ 1/2) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1/2) :
    0 ≤ splitDiscriminant a b := by
  have hp : a*b ≤ 1/4 := by
    calc
      _ ≤ (1/2:ℝ)*(1/2) := mul_le_mul ha₁ hb₁ hb₀ (by norm_num)
      _ = _ := by norm_num
  have hD : tribesSplitGramDet a b ≤ 1/16 := by
    unfold tribesSplitGramDet
    calc
      _ ≤ (1/4:ℝ)*(1/4) :=
        mul_le_mul (by nlinarith [sq_nonneg (a-1/2)])
          (by nlinarith [sq_nonneg (b-1/2)]) (by nlinarith) (by norm_num)
      _ = _ := by norm_num
  have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (3:ℝ)/4)
    (show (3:ℝ)/4 ≤ 1-a*b by linarith) 2
  unfold splitDiscriminant
  linarith only [hs, hD]

theorem tribesSplitSquared_sum (a b : ℝ) :
    tribesSplitSquaredLarge a b + tribesSplitSquaredSmall a b = 1-a*b := by
  unfold tribesSplitSquaredLarge tribesSplitSquaredSmall
  ring

theorem tribesSplitSquared_mul {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1/2) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1/2) :
    tribesSplitSquaredLarge a b * tribesSplitSquaredSmall a b = tribesSplitGramDet a b := by
  have h : (Real.sqrt (splitDiscriminant a b))^2 = (1-a*b)^2 - 4*tribesSplitGramDet a b :=
    Real.sq_sqrt (splitDiscriminant_nonneg ha₀ ha₁ hb₀ hb₁)
  unfold tribesSplitSquaredLarge tribesSplitSquaredSmall
  nlinarith only [h]

/-- The Gram spectrum consists of the two explicitly computed roots. -/
theorem tribesSplitFactorMatrix_gram_charpoly {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1/2) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1/2) :
    ((tribesSplitFactorMatrix a b).transpose * tribesSplitFactorMatrix a b).charpoly =
      (X-C (tribesSplitSquaredLarge a b))*(X-C (tribesSplitSquaredSmall a b)) := by
  rw [Matrix.charpoly_fin_two,
    tribesSplitFactorMatrix_gram_trace ha₀ (ha₁.trans (by norm_num)) hb₀ (hb₁.trans (by norm_num)),
    tribesSplitFactorMatrix_gram_det ha₀ (ha₁.trans (by norm_num)) hb₀ (hb₁.trans (by norm_num)),
    ← tribesSplitSquared_sum a b, ← tribesSplitSquared_mul ha₀ ha₁ hb₀ hb₁, map_add, map_mul]
  ring

theorem tribesSplitSquared_bounds {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1/2) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1/2) :
    let p := a*b
    let L := tribesSplitSquaredLarge a b
    let S := tribesSplitSquaredSmall a b
    (1-p)/2 ≤ L ∧ L ≤ 1-p ∧ p/4 ≤ S ∧ S ≤ 3*p ∧ Real.exp (-11*p) ≤ L := by
  let p := a*b
  let L := tribesSplitSquaredLarge a b
  let S := tribesSplitSquaredSmall a b
  have hp0 : 0 ≤ p := mul_nonneg ha₀ hb₀
  have hp1 : p ≤ 1/4 := by
    have h := mul_le_mul ha₁ hb₁ hb₀ (by norm_num : (0:ℝ) ≤ 1/2)
    norm_num at h
    exact h
  have hD0 : p/4 ≤ tribesSplitGramDet a b := by
    have h := mul_le_mul (show (1:ℝ)/2 ≤ 1-a by linarith) (show (1:ℝ)/2 ≤ 1-b by linarith)
      (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ 1-a)
    have h' := mul_le_mul_of_nonneg_left h hp0
    unfold tribesSplitGramDet p at *
    linarith only [h']
  have hD1 : tribesSplitGramDet a b ≤ p := by
    have h : (1-a)*(1-b) ≤ 1 := by
      simpa only [mul_one] using
        mul_le_mul (sub_le_self 1 ha₀) (sub_le_self 1 hb₀)
          (sub_nonneg.mpr (hb₁.trans (by norm_num))) (zero_le_one' ℝ)
    have h' := mul_le_mul_of_nonneg_left h hp0
    unfold tribesSplitGramDet p at *
    linarith only [h']
  have hsum : L+S = 1-p := tribesSplitSquared_sum a b
  have hprod : L*S = tribesSplitGramDet a b := tribesSplitSquared_mul ha₀ ha₁ hb₀ hb₁
  have hL₀ : (1-p)/2 ≤ L := by
    unfold L tribesSplitSquaredLarge p
    linarith only [Real.sqrt_nonneg (splitDiscriminant a b)]
  have hLpos : 0 < L := by linarith only [hL₀,hp1]
  have hS₀ : 0 ≤ S := by
    apply nonneg_of_mul_nonneg_left _ hLpos
    rw [mul_comm S L,hprod]
    exact (div_nonneg hp0 (by norm_num)).trans hD0
  have hL₁ : L ≤ 1-p := by linarith only [hsum,hS₀]
  have hLS₀ : p/4 ≤ S := by
    calc
      _ ≤ L*S := hprod.symm ▸ hD0
      _ ≤ S := by
        rw [mul_comm]
        exact mul_le_of_le_one_right hS₀ (by linarith only [hL₁,hp0])
  have hLS₁ : S ≤ 3*p := by
    have hL₃ : (3:ℝ)/8 ≤ L := by linarith only [hL₀,hp1]
    have h := mul_le_mul_of_nonneg_right hL₃ hS₀
    linarith only [h,hprod,hD1,hp0]
  have hLog : -11*p ≤ Real.log L := by
    have h₁ : -11*p ≤ (L-1)/L := by
      apply (le_div_iff₀ hLpos).mpr
      have hL₃ : (3:ℝ)/8 ≤ L := by linarith only [hL₀,hp1]
      nlinarith only [mul_le_mul_of_nonneg_left hL₃ (show 0 ≤ 11*p by positivity),hsum,hLS₁,hp0]
    have h₂ : (L-1)/L = 1 - L⁻¹ := by field_simp [hLpos.ne']
    exact (h₁.trans_eq h₂).trans (Real.one_sub_inv_le_log_of_pos hLpos)
  exact ⟨hL₀,hL₁,hLS₀,hLS₁,(Real.le_log_iff_exp_le hLpos).mp hLog⟩

end
end LeanPapers.LowRankCuts
