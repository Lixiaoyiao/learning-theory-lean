import LeanPapers.LowRankCuts.BagOrdering
import LeanPapers.LowRankCuts.SweepCoordinates

/-! Reindexing bag cuts into the learner's prefix unfoldings. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical Matrix

noncomputable section

private theorem pos_prefix_left {n j : ℕ} (pos : Equiv.Perm (Fin n)) (hj : j ≤ n) (i : Fin j) :
    (pos (prefixLayout hj pos.symm (.inl i))).val = i.val := by
  simp [prefixLayout]

private theorem pos_prefix_right {n j : ℕ} (pos : Equiv.Perm (Fin n)) (hj : j ≤ n) (i : Fin (n-j)) :
    (pos (prefixLayout hj pos.symm (.inr i))).val = j+i.val := by
  simp [prefixLayout]

private theorem mem_prefixIndices_pos {n j : ℕ} (pos : Equiv.Perm (Fin n)) (v : Fin n) :
    v ∈ prefixIndices (fun x => (pos x).val) j ↔ (pos v).val < j := by
  simp [prefixIndices]

def positionLeftEquiv {n j : ℕ} (pos : Equiv.Perm (Fin n)) (hj : j ≤ n) :
    Fin j ≃ ↥(prefixIndices (fun x => (pos x).val) j) where
  toFun i := ⟨prefixLayout hj pos.symm (.inl i), (mem_prefixIndices_pos pos _).mpr (by
    rw [pos_prefix_left]; exact i.isLt)⟩
  invFun v := ⟨(pos v.1).val, (mem_prefixIndices_pos pos v.1).mp v.2⟩
  left_inv i := Fin.ext (pos_prefix_left pos hj i)
  right_inv v := by
    apply Subtype.ext
    apply pos.injective
    apply Fin.ext
    exact pos_prefix_left pos hj _

def positionRightEquiv {n j : ℕ} (pos : Equiv.Perm (Fin n)) (hj : j ≤ n) :
    Fin (n-j) ≃ ↥((prefixIndices (fun x => (pos x).val) j)ᶜ) where
  toFun i := ⟨prefixLayout hj pos.symm (.inr i), Finset.mem_compl.mpr (fun h => by
    have ht := (mem_prefixIndices_pos pos _).mp h
    rw [pos_prefix_right] at ht
    omega)⟩
  invFun v := ⟨(pos v.1).val-j, by
    have h₀ : j ≤ (pos v.1).val := le_of_not_gt (fun h => Finset.mem_compl.mp v.2
      ((mem_prefixIndices_pos pos _).mpr h))
    have hn := (pos v.1).isLt
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (pos (prefixLayout hj pos.symm (.inr i))).val-j = _
    rw [pos_prefix_right]
    omega
  right_inv v := by
    apply Subtype.ext
    apply pos.injective
    apply Fin.ext
    have h₀ : j ≤ (pos v.1).val := le_of_not_gt (fun h => Finset.mem_compl.mp v.2
      ((mem_prefixIndices_pos pos _).mpr h))
    change (pos (prefixLayout hj pos.symm (.inr _))).val = (pos v.1).val
    rw [pos_prefix_right]
    exact Nat.add_sub_of_le h₀

/-- A certificate formulated on a positional cut gives the usual cut
certificate, by row/column bijections and uniform-average invariance. -/
theorem positionCut_to_lowRank {n R : ℕ} (pos : Equiv.Perm (Fin n))
    (v : Cube (Fin n) → ℝ) (δ : ℝ)
    (h : ∀ j, 0 < j → j < n →
      let L := prefixIndices (fun x => (pos x).val) j
      ∃ M : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℝ,
        M.rank ≤ R ∧ l2Norm (fun z => v z - M (restrictCutSides L z).1 (restrictCutSides L z).2) ≤ δ) :
    HasLowRankCuts pos.symm v R δ := by
  intro j hj hjn
  let L := prefixIndices (fun x => (pos x).val) j
  let lay := prefixLayout hjn.le pos.symm
  let eL := positionLeftEquiv pos hjn.le
  let eR := positionRightEquiv pos hjn.le
  let fL : Cube (Fin j) ≃ Cube ↥L := Equiv.arrowCongr eL (Equiv.refl Bool)
  let fR : Cube (Fin (n-j)) ≃ Cube ↥(Lᶜ) := Equiv.arrowCongr eR (Equiv.refl Bool)
  obtain ⟨M, hM, herr⟩ := h j hj hjn
  refine ⟨M.submatrix fL fR, ?_, ?_⟩
  · change (M.submatrix fL fR).rank ≤ R
    rw [Matrix.rank_submatrix]
    exact hM
  have hf (p : Cube (Fin j) × Cube (Fin (n-j))) :
      restrictCutSides L (joinCubeEquiv lay p) = (fL p.1, fR p.2) := by
    apply Prod.ext
    · funext x
      have he : lay (.inl (eL.symm x)) = x.1 := by
        exact congrArg (fun z : ↥L => z.1) (eL.apply_symm_apply x)
      change joinCube lay p.1 p.2 x.1 = p.1 (eL.symm x)
      rw [← he]
      simp [joinCube]
    · funext y
      have he : lay (.inr (eR.symm y)) = y.1 := by
        exact congrArg (fun z : ↥(Lᶜ) => z.1) (eR.apply_symm_apply y)
      change joinCube lay p.1 p.2 y.1 = p.2 (eR.symm y)
      rw [← he]
      simp [joinCube]
  let e := joinCubeEquiv lay
  let q (z : Cube (Fin n)) := v z - M (restrictCutSides L z).1 (restrictCutSides L z).2
  have heq : (fun p => (unfoldCut lay v - M.submatrix fL fR) p.1 p.2) = fun p => q (e p) := by
    funext p
    change v (e p) - M (fL p.1) (fR p.2) = q (e p)
    simp only [q, e, hf]
  change cutL2 (unfoldCut lay v - M.submatrix fL fR) ≤ δ
  rw [cutL2, heq]
  unfold l2Norm l2Sq
  change Real.sqrt (average (fun p => q (e p)^2)) ≤ δ
  rw [average_equiv e (fun z => q z^2)]
  exact herr

end
end LeanPapers.LowRankCuts
