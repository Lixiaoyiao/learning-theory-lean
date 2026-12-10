import LeanPapers.LowRankCuts.Boosting

/-! The residual-boosting evaluator need not keep the cut rank of a weak score. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

noncomputable section

/-- Two bounded rank-one scores suffice to produce a signed boosted
prediction of rank two across the same cut. -/
theorem boosted_cutRank_can_exceed_each_weak_cutRank :
    ∃ u v : Fin 2 × Fin 2 → ℝ, IsBounded u ∧ IsBounded v ∧
      cutRank (fun i j => u (i,j)) ≤ 1 ∧ cutRank (fun i j => v (i,j)) ≤ 1 ∧
      cutRank (fun i j => signed (evaluateScore (1/2) [.weak v,.weak u] (i,j))) = 2 := by
  classical
  let u (p : Fin 2 × Fin 2) : ℝ := bitValue (decide (p.1 = 1))
  let v (p : Fin 2 × Fin 2) : ℝ := bitValue (decide (p.2 = 1))
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => u (i,j)
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j => v (i,j)
  let C : Matrix (Fin 2) (Fin 2) ℝ := fun i j => signed (evaluateScore (1/2) [.weak v,.weak u] (i,j))
  refine ⟨u,v,?_,?_,?_,?_,?_⟩
  · intro p
    by_cases h : p.1 = 1 <;> norm_num [u,bitValue,h]
  · intro p
    by_cases h : p.2 = 1 <;> norm_num [v,bitValue,h]
  · change A.rank ≤ 1
    rw [← Matrix.rank_transpose]
    exact (cutRank_lookup (fun _ : Fin 2 => (0 : Fin 1)) (fun _ j => u (j,0))).trans_eq (by simp)
  · change B.rank ≤ 1
    exact (cutRank_lookup (fun _ : Fin 2 => (0 : Fin 1)) (fun _ j => v (0,j))).trans_eq (by simp)
  · change C.rank = 2
    have hd : C.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [C,evaluateScore,ScoreMove.direction,clippedUpdate,clip,signed,u,v,bitValue]
    have hu := Matrix.rank_mul_eq_left_of_isUnit_det C (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (isUnit_iff_ne_zero.mpr hd)
    simpa using hu

end
end LeanPapers.LowRankCuts
