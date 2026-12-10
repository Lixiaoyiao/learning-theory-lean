import LeanPapers.LowRankCuts.RankPairing
import LeanPapers.LowRankCuts.Walsh

/-! The explicit flat-spectrum obstruction at the balanced Walsh–Hadamard cut. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix
noncomputable section

def cubeComplement {I : Type*} : Cube I ≃ Cube I where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := funext fun i => Bool.not_not (x i)
  right_inv x := funext fun i => Bool.not_not (x i)

def walshHadamard {I : Type*} [Fintype I] [DecidableEq I] (x y : Cube I) : ℝ :=
  walsh y (cubeComplement x)

def booleanDotWeight {I : Type*} [Fintype I] [DecidableEq I] (x y : Cube I) : ℕ :=
  (Finset.univ.filter (fun i => x i = true ∧ y i = true)).card

theorem walshHadamard_eq_sign {I : Type*} [Fintype I] [DecidableEq I] (x y : Cube I) :
    walshHadamard x y = (-1:ℝ)^booleanDotWeight x y := by
  classical
  have h (i : I) : walshBit (y i) (cubeComplement x i) = if x i = true ∧ y i = true then (-1 : ℝ) else 1 := by
    cases hx : x i <;> cases y i <;> simp [walshBit, bitValue, cubeComplement, hx]
  unfold walshHadamard walsh booleanDotWeight
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem walshHadamard_sq {I : Type*} [Fintype I] [DecidableEq I] (x y : Cube I) :
    walshHadamard x y ^ 2 = 1 := by
  rw [walshHadamard_eq_sign, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem hadamard_projection_energy {I : Type*} [Fintype I] [DecidableEq I] (a : Cube I → ℝ) :
    l2Sq (projectedCoordinate (fun z : Cube I × Cube I => walshHadamard z.1 z.2) a) =
      (Fintype.card (Cube I) : ℝ)⁻¹ * l2Sq a := by
  have hp (y : Cube I) :
      projectedCoordinate (fun z : Cube I × Cube I => walshHadamard z.1 z.2) a y =
        walshCoeff (a ∘ cubeComplement) y := by
    unfold projectedCoordinate walshCoeff correlation
    calc
      _ = average (fun x : Cube I => walshHadamard (cubeComplement x) y * a (cubeComplement x)) :=
        (average_equiv cubeComplement (fun x => walshHadamard x y * a x)).symm
      _ = _ := by
        apply congrArg average
        funext x
        change walsh y (cubeComplement.symm (cubeComplement x)) * a (cubeComplement x) =
          a (cubeComplement x) * walsh y x
        rw [Equiv.symm_apply_apply, mul_comm]
  unfold l2Sq at ⊢
  change average (fun y => projectedCoordinate (fun z : Cube I × Cube I => walshHadamard z.1 z.2) a y ^ 2) =
    (Fintype.card (Cube I) : ℝ)⁻¹ * l2Sq a
  simp_rw [hp]
  unfold average
  rw [walsh_parseval]
  congr 1
  exact average_equiv cubeComplement (fun x => a x ^ 2)

private theorem l2Sq_sub_eq {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    l2Sq (fun x => f x-g x) = l2Sq f + l2Sq g - 2*correlation f g := by
  have h (x : Ω) : (f x-g x)^2 = f x^2+g x^2 - 2*(f x*g x) := by ring
  simp only [l2Sq, correlation, h, average_sub, average_add, average_const_mul]

/-- For the explicit Boolean inner-product labels, each of the uniform
singular directions carries weight `1 / card (Cube I)`. -/
theorem walshHadamard_rank_squared_error {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix (Cube I) (Cube I) ℝ) (R : ℕ) (hr : cutRank A ≤ R) :
    1-(R:ℝ)/(Fintype.card (Cube I):ℝ) ≤
      l2Sq (fun z : Cube I × Cube I => walshHadamard z.1 z.2 - A z.1 z.2) := by
  let N : ℝ := Fintype.card (Cube I)
  let h (z : Cube I × Cube I) := walshHadamard z.1 z.2
  let a (z : Cube I × Cube I) := A z.1 z.2
  let κ := Real.sqrt N⁻¹
  let μ := κ * Real.sqrt (cutRank A : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := Cube I))
  have hu (u : Cube I → ℝ) (hu : l2Sq u = 1) : l2Norm (projectedCoordinate h u) ≤ κ := by
    unfold l2Norm κ
    rw [hadamard_projection_energy, hu, mul_one]
  have hp := rank_pairing_le h A (Real.sqrt_nonneg _) hu
  have hc : correlation h a ≤ μ*l2Norm a := (le_abs_self _).trans hp
  have hH : l2Sq h = 1 := by
    unfold l2Sq h
    simp_rw [walshHadamard_sq]
    exact average_const _
  have hμ : μ^2 = (cutRank A : ℝ)/N := by
    unfold μ κ
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hN.le), Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hR : (cutRank A : ℝ)/N ≤ (R:ℝ)/N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) hN.le
  have hl : 1-μ^2 ≤ l2Sq (fun z => h z-a z) := by
    rw [l2Sq_sub_eq, hH, ← l2Norm_sq]
    nlinarith [sq_nonneg (l2Norm a - μ)]
  rw [hμ] at hl
  exact (sub_le_sub_left hR 1).trans hl

theorem middleWalshHadamard_rank_squared_error (m R : ℕ)
    (A : Matrix (Cube (Fin m)) (Cube (Fin m)) ℝ) (hr : cutRank A ≤ R) :
    1 - (R:ℝ)/2^m ≤ l2Sq (fun z : Cube (Fin m) × Cube (Fin m) =>
      (-1:ℝ)^booleanDotWeight z.1 z.2 - A z.1 z.2) := by
  simpa only [walshHadamard_eq_sign, Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] using walshHadamard_rank_squared_error A R hr

end
end LeanPapers.LowRankCuts

