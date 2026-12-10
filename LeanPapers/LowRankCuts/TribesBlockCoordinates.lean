import LeanPapers.LowRankCuts.TribesSpectrum
import LeanPapers.LowRankCuts.TribesSplitFactorSpectrum
import LeanPapers.LowRankCuts.PrefixGeometry

/-! The split and unsplit coefficient vectors on the actual Boolean blocks. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
noncomputable section

theorem tribesBlockIndicator_mean (w : ℕ) :
    average (tribesBlockIndicator (w := w)) = tribesBlockProbability w := by
  simp [average,tribesBlockIndicator,tribesBlockProbability,Fintype.card_bool]

theorem tribesBlockProbability_pos (w : ℕ) : 0 < tribesBlockProbability w := by
  unfold tribesBlockProbability
  positivity

theorem tribesBlockProbability_le_half {w : ℕ} (hw : 0 < w) :
    tribesBlockProbability w ≤ 1/2 := by
  unfold tribesBlockProbability
  rw [←one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw

theorem tribesBlockProbability_add (a b : ℕ) :
    tribesBlockProbability (a+b) = tribesBlockProbability a*tribesBlockProbability b := by
  simp only [tribesBlockProbability,pow_add,mul_inv_rev]
  ring

/-- Local orthonormal basis consisting of the constant and centered indicator. -/
def tribesBlockCoordinates (w : ℕ) (i : Fin 2) (x : Cube (Fin w)) : ℝ :=
  tribesSplitCoordinates (tribesBlockProbability w) (tribesBlockIndicator x) i

theorem tribesBlockCoordinates_orthonormal (w : ℕ) (hw : 0 < w) :
    UniformON (tribesBlockCoordinates w) := by
  let p := tribesBlockProbability w
  let B := tribesBlockIndicator (w := w)
  let t := Real.sqrt (p*(1-p))
  let c (x : Cube (Fin w)) := (B x-p)/t
  have hp : 0 < p := tribesBlockProbability_pos w
  have hp₁ : p < 1 := (tribesBlockProbability_le_half hw).trans_lt (by norm_num)
  have hS : t^2 = p*(1-p) := Real.sq_sqrt (mul_nonneg hp.le (by linarith))
  have hmean : average B = p := tribesBlockIndicator_mean w
  have hzero : average c = 0 := by
    unfold c
    simp only [div_eq_mul_inv,average_mul_const,average_sub,average_const,hmean,sub_self,zero_mul]
  have hone : average (fun x => c x*c x) = 1 := by
    have h (x : Cube (Fin w)) : c x*c x = (t^2)⁻¹*(B x-2*p*B x+p^2) := by
      have hB : (B x)^2 = B x := by unfold B tribesBlockIndicator; split <;> norm_num
      unfold c
      rw [←sq,div_pow,div_eq_mul_inv,mul_comm]
      congr 1
      linear_combination hB
    simp only [h,average_const_mul,average_add,average_sub,average_const,mul_assoc,hmean]
    have he : p-2*(p*p)+p^2 = p*(1-p) := by ring
    have hm : p*(1-p) ≠ 0 := mul_ne_zero hp.ne' (sub_pos.mpr hp₁).ne'
    rw [hS,he,inv_mul_cancel₀ hm]
  intro i j
  fin_cases i <;> fin_cases j
  · change average (fun _ : Cube (Fin w) => (1:ℝ)*1) = 1
    simpa only [mul_one] using average_const 1 (Ω := Cube (Fin w))
  · change average (fun x => 1*c x) = 0
    simpa only [one_mul] using hzero
  · change average (fun x => c x*1) = 0
    simpa only [mul_one] using hzero
  · change average (fun x => c x*c x) = 1
    exact hone

/-- When an entire block lies on one side, its inactive indicator has
squared norm equal to its inactivity probability. -/
theorem tribesBlockInactive_sq_mean (w : ℕ) :
    average (fun x : Cube (Fin w) => (1-tribesBlockIndicator x)^2) = 1-tribesBlockProbability w := by
  have h (x : Cube (Fin w)) : (1-tribesBlockIndicator x)^2 = 1-tribesBlockIndicator x := by
    unfold tribesBlockIndicator
    split <;> norm_num
  simp_rw [h]
  rw [average_sub,average_const,tribesBlockIndicator_mean]

theorem tribesBlockZero_active (x : Cube (Fin 0)) : tribesBlockIndicator x = 1 := by
  unfold tribesBlockIndicator
  rw [if_pos (Subsingleton.elim _ _)]

/-- The normalized coefficient of a split Boolean block agrees exactly
with its explicit two-by-two matrix. -/
theorem tribesBlockFactor_coefficient (w₁ w₂ : ℕ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (i j : Fin 2) :
    correlation
      (fun z : Cube (Fin w₁) × Cube (Fin w₂) =>
        1 - tribesBlockIndicator z.1 * tribesBlockIndicator z.2)
      (tensorFamily (tribesBlockCoordinates w₁) (tribesBlockCoordinates w₂) (i,j)) =
      tribesSplitFactorMatrix (tribesBlockProbability w₁) (tribesBlockProbability w₂) i j := by
  let a := tribesBlockProbability w₁
  let b := tribesBlockProbability w₂
  let M := tribesSplitFactorMatrix a b
  let φ := tribesBlockCoordinates w₁
  let ψ := tribesBlockCoordinates w₂
  let T := tensorFamily φ ψ
  have hA : 0 < a := tribesBlockProbability_pos w₁
  have hB : 0 < b := tribesBlockProbability_pos w₂
  have hA₁ : a < 1 := (tribesBlockProbability_le_half hw₁).trans_lt (by norm_num)
  have hB₁ : b < 1 := (tribesBlockProbability_le_half hw₂).trans_lt (by norm_num)
  have hON : UniformON T := tensorFamily_orthonormal φ ψ
    (tribesBlockCoordinates_orthonormal w₁ hw₁) (tribesBlockCoordinates_orthonormal w₂ hw₂)
  have hProd (z : Cube (Fin w₁) × Cube (Fin w₂)) :
      (1-tribesBlockIndicator z.1*tribesBlockIndicator z.2) * T (i,j) z =
        ∑ x, ∑ y, M x y*(T (x,y) z*T (i,j) z) := by
    rw [←tribesSplitFactorMatrix_representation hA hA₁ hB hB₁]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change φ x z.1*M x y*ψ y z.2*T (i,j) z = M x y*((φ x z.1*ψ y z.2)*T (i,j) z)
    ring
  change average (fun z => (1-tribesBlockIndicator z.1*tribesBlockIndicator z.2)*T (i,j) z) = M i j
  simp_rw [hProd,average_fintype_sum,average_const_mul]
  change (∑ x,∑ y, M x y * correlation (T (x,y)) (T (i,j))) = _
  have hT (x y : Fin 2) : correlation (T (x,y)) (T (i,j)) = if (x,y) = (i,j) then 1 else 0 :=
    hON (x,y) (i,j)
  simp_rw [hT]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hy
      have h : (i,y) ≠ (i,j) := fun he => hy (congrArg Prod.snd he)
      simp [h]
    · simp
  · intro x _ hx
    have h (y : Fin 2) : (x,y) ≠ (i,j) := fun he => hx (congrArg Prod.fst he)
    simp [h]
  · simp

end
end LeanPapers.LowRankCuts
