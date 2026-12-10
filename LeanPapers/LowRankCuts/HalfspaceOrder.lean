import LeanPapers.LowRankCuts.Halfspaces
import Mathlib.Tactic.FinCases

/-! The order-uniform bound in Lemma 3.1 does not imply invariance of exact cut rank. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix BigOperators

noncomputable section

private def andTwo : Cube (Unit ⊕ Bool) → ℝ :=
  halfspace (fun i => Sum.elim (fun _ => 0) (fun _ => 1) i) 1

private theorem andTwo_apply (z : Cube (Unit ⊕ Bool)) :
    andTwo z = if z (.inr false) && z (.inr true) then 1 else -1 := by
  unfold andTwo halfspace
  rw [Fintype.sum_sum_type]
  cases h₀ : z (.inr false) <;> cases h₁ : z (.inr true) <;>
    norm_num [Fintype.sum_bool, bitValue, signed, h₀, h₁]

private def leftRows : Fin 2 ≃ Cube Unit where
  toFun i _ := decide (i = 1)
  invFun x := if x () then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv x := by funext u; cases u; cases hx : x () <;> simp [hx]

private def rightCols (i : Fin 2) (b : Bool) : Bool :=
  if b = false then decide (i = 1) else false

/-- At the one-bit cut, exchanging an ignored coordinate and a relevant
coordinate can increase the exact cut rank of the same halfspace. -/
theorem halfspace_exact_cut_rank_order_counterexample :
    cutRank (unfoldCut (Equiv.refl (Unit ⊕ Bool)) andTwo) <
      cutRank (unfoldCut (Equiv.swap (.inl ()) (.inr true)) andTwo) := by
  classical
  let A := unfoldCut (Equiv.refl (Unit ⊕ Bool)) andTwo
  let B := unfoldCut (Equiv.swap (α := Unit ⊕ Bool) (.inl ()) (.inr true)) andTwo
  let rep : Matrix (Fin 1) (Cube Bool) ℝ := fun _ y =>
    if y false && y true then 1 else -1
  have hA : A = fun x y => rep ((fun _ : Cube Unit => (0 : Fin 1)) x) y := by
    ext x y
    simp [A, rep, unfoldCut, andTwo_apply, joinCube]
  have hAr : cutRank A ≤ 1 := by
    rw [hA]
    simpa using cutRank_lookup (X := Cube Unit) (fun _ => (0 : Fin 1)) rep
  let T : Matrix (Fin 2) (Fin 2) ℝ := Bᵀ.submatrix rightCols leftRows
  have hT : ∀ i j, T i j = if i = 1 ∧ j = 1 then 1 else -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, B, leftRows, rightCols, unfoldCut, Equiv.swap_apply_def, andTwo_apply, joinCube] <;>
      simp [rightCols]
  have hdet : T.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [hT]
  have hTr : T.rank = 2 := by
    have h := Matrix.rank_mul_eq_left_of_isUnit_det T (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (isUnit_iff_ne_zero.mpr hdet)
    simpa using h
  have hBr : 2 ≤ cutRank B := by
    have hb := Matrix.rank_submatrix_le rightCols leftRows Bᵀ
    change T.rank ≤ Bᵀ.rank at hb
    rw [hTr, Matrix.rank_transpose] at hb
    exact hb
  exact lt_of_le_of_lt hAr (lt_of_lt_of_le (by decide : 1 < 2) hBr)

end

end LeanPapers.LowRankCuts
