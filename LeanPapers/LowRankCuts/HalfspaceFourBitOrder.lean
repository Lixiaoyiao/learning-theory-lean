import LeanPapers.LowRankCuts.HalfspaceOrder

/-! Exact ranks for the four-variable threshold in the page 2 correction. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix BigOperators

noncomputable section

def fourBitOrderExample : Cube (Bool ⊕ Bool) → ℝ :=
  halfspace (Sum.elim (fun _ => 1) (fun _ => 2)) (-3)

private abbrev grouped : Bool ⊕ Bool ≃ Bool ⊕ Bool := Equiv.refl _
private abbrev interleaved : Bool ⊕ Bool ≃ Bool ⊕ Bool := Equiv.swap (.inl true) (.inr false)

private theorem grouped_eval (x y : Cube Bool) :
    unfoldCut grouped fourBitOrderExample x y =
      if !(x false && x true) && !(y false || y true) then -1 else 1 := by
  unfold unfoldCut fourBitOrderExample halfspace
  rw [Fintype.sum_sum_type]
  cases a : x false <;> cases b : x true <;> cases c : y false <;> cases d : y true <;>
    norm_num [Fintype.sum_bool,Equiv.refl,joinCube,signed,bitValue,a,b,c,d]

private theorem interleaved_eval (x y : Cube Bool) :
    unfoldCut interleaved fourBitOrderExample x y =
      if !x true && !y true && (!x false || !y false) then -1 else 1 := by
  have h₀ : interleaved (.inl false) = .inl false := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h₁ : interleaved (.inr true) = .inr true := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h₂ : interleaved (.inl true) = .inr false := Equiv.swap_apply_left _ _
  have h₃ : interleaved (.inr false) = .inl true := Equiv.swap_apply_right _ _
  rw [fourBitOrderExample,unfoldCut_halfspace,Fintype.sum_bool,Fintype.sum_bool,h₀,h₁,h₂,h₃]
  cases a : x false <;> cases b : x true <;> cases c : y false <;> cases d : y true <;>
    norm_num [signed,bitValue,a,b,c,d]

private theorem minor_lower_rank {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
    [DecidableEq K] (M : Matrix X Y ℝ) (r : K → X) (s : K → Y)
    (h : (M.submatrix r s).det ≠ 0) : Fintype.card K ≤ cutRank M := by
  let B := M.submatrix r s
  have hr := Matrix.rank_mul_eq_left_of_isUnit_det B (1 : Matrix K K ℝ) (isUnit_iff_ne_zero.mpr h)
  have he : B.rank = Fintype.card K := by simpa using hr
  let C := M.submatrix r (Equiv.refl Y)
  have hC : C.rank ≤ M.rank := Matrix.rank_submatrix_le r (Equiv.refl Y) M
  have hB := Matrix.rank_submatrix_le s (Equiv.refl K) Cᵀ
  change Bᵀ.rank ≤ Cᵀ.rank at hB
  rw [Matrix.rank_transpose,Matrix.rank_transpose] at hB
  exact he.symm.trans_le (hB.trans hC)

private def groupedRep (i : Fin 2) (_ : Bool) : Bool := decide (i = 1)

private def interleavedRep (i : Fin 3) (j : Bool) : Bool :=
  if j then decide (i = 2) else decide (i = 1)

/-- The two balanced cuts `12|34` and `13|24` of the same threshold
function have exact ranks two and three, respectively. -/
theorem fourBitOrderExample_exact_ranks :
    cutRank (unfoldCut grouped fourBitOrderExample) = 2 ∧
      cutRank (unfoldCut interleaved fourBitOrderExample) = 3 := by
  classical
  constructor
  · apply le_antisymm
    · let bin (x : Cube Bool) : Fin 2 := if x false && x true then 1 else 0
      let table : Matrix (Fin 2) (Cube Bool) ℝ := fun i y => unfoldCut grouped fourBitOrderExample (groupedRep i) y
      have h : unfoldCut grouped fourBitOrderExample = fun x y => table (bin x) y := by
        ext x y
        simp only [table,grouped_eval]
        cases h₀ : x false <;> cases h₁ : x true <;> simp [bin,groupedRep,h₀,h₁]
      rw [h]
      simpa using cutRank_lookup bin table
    · let cols (i : Fin 2) (b : Bool) : Bool := b && decide (i = 1)
      apply minor_lower_rank _ groupedRep cols
      rw [Matrix.det_fin_two]
      norm_num [Matrix.submatrix,grouped_eval,groupedRep,cols]
  · apply le_antisymm
    · let bin (x : Cube Bool) : Fin 3 := if x true then 2 else if x false then 1 else 0
      let table : Matrix (Fin 3) (Cube Bool) ℝ := fun i y => unfoldCut interleaved fourBitOrderExample (interleavedRep i) y
      have h : unfoldCut interleaved fourBitOrderExample = fun x y => table (bin x) y := by
        ext x y
        simp only [table,interleaved_eval]
        cases h₀ : x false <;> cases h₁ : x true <;> simp [bin,interleavedRep,h₀,h₁]
      rw [h]
      simpa using cutRank_lookup bin table
    · let cols (i : Fin 3) (b : Bool) : Bool := if b then decide (i = 1) else decide (i = 2)
      apply minor_lower_rank _ interleavedRep cols
      rw [Matrix.det_fin_three]
      norm_num [Matrix.submatrix,interleaved_eval,interleavedRep,cols,Fin.ext_iff]

end
end LeanPapers.LowRankCuts
