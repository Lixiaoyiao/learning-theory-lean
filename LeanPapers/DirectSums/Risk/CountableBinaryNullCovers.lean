import LeanPapers.DirectSums.Risk.BinaryNullCoverCode

/-! A uniform, measurable countable union of guarded binary cylinder codes. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section

/-- Divide the budget of level `k` among the input codes by using level
`k+i+1` of input `i`. Invalid input codes contribute no cylinders. -/
def countableBinaryNullCover (codes : ℕ → ℕ → Bool) (bit : ℕ) : Bool :=
  match Encodable.decode (α := ℕ × List Bool) bit with
  | none => false
  | some (k,p) => decide (∃ i, BinaryCoverValid (codes i) ∧ binaryCoverActive (codes i) (k+i+1) p)

theorem countableBinaryNullCover_active (codes : ℕ → ℕ → Bool) (k : ℕ) (p : List Bool) :
    binaryCoverActive (countableBinaryNullCover codes) k p ↔
      ∃ i, BinaryCoverValid (codes i) ∧ binaryCoverActive (codes i) (k+i+1) p := by
  simp only [binaryCoverActive,binaryCoverBitIndex,countableBinaryNullCover,Encodable.encodek,decide_eq_true_eq]

theorem countableBinaryNullCover_valid (codes : ℕ → ℕ → Bool) : BinaryCoverValid (countableBinaryNullCover codes) := by
  intro k F hOverBudget hActive
  have hSource (p : F) := (countableBinaryNullCover_active codes k p.val).mp (hActive p.val p.property)
  choose i hCode hWord using hSource
  let owner (p : List Bool) : ℕ := if hp : p ∈ F then i ⟨p,hp⟩ else 0
  have hOwner (p : List Bool) (hp : p ∈ F) : owner p = i ⟨p,hp⟩ := dif_pos hp
  have hBudget (j : ℕ) (hj : j ∈ F.image owner) :
      binaryCoverCost (F.filter fun p => owner p = j) ≤ (1/2:ℝ≥0∞)^(k+j+1) := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hj
    have hValid : BinaryCoverValid (codes j) := by
      rw [← he,hOwner p hp]
      exact hCode ⟨p,hp⟩
    refine le_of_not_gt (fun hgt => hValid (k+j+1) _ hgt ?_)
    intro q hq
    obtain ⟨hqF,hqj⟩ := Finset.mem_filter.mp hq
    rw [← hqj,hOwner q hqF]
    exact hWord ⟨q,hqF⟩
  apply hOverBudget.not_ge
  calc
    binaryCoverCost F = ∑ j ∈ F.image owner, binaryCoverCost (F.filter fun p => owner p = j) := by
      unfold binaryCoverCost
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem owner hp) _
    _ ≤ ∑ j ∈ F.image owner, (1/2:ℝ≥0∞)^(k+j+1) := Finset.sum_le_sum hBudget
    _ ≤ ∑' j : ℕ, (1/2:ℝ≥0∞)^(k+j+1) := ENNReal.sum_le_tsum _
    _ = (1/2:ℝ≥0∞)^k := by
      have hPow (j : ℕ) : (1/2:ℝ≥0∞)^(k+j+1) = ((1/2:ℝ≥0∞)^k*(1/2))*(1/2)^j := by
        rw [show k+j+1 = (k+1)+j by omega,pow_add,pow_succ]
      have hGeom : (∑' j : ℕ, (1/2:ℝ≥0∞)^j) = 2 := by
        simpa only [one_div] using ENNReal.tsum_geometric_two
      simp_rw [hPow]
      rw [ENNReal.tsum_mul_left,hGeom,mul_assoc,one_div,
        ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num),mul_one]

theorem binaryCoveredSet_subset_countableBinaryNullCover (codes : ℕ → ℕ → Bool) (i : ℕ)
    (hc : BinaryCoverValid (codes i)) : binaryCoveredSet (codes i) ⊆ binaryCoveredSet (countableBinaryNullCover codes) := by
  intro x hx
  apply mem_iInter.mpr
  intro k
  obtain ⟨p,hp,hx'⟩ := mem_iInter.mp hx (k+i+1)
  exact ⟨p,(countableBinaryNullCover_active codes k p).mpr ⟨i,hc,hp⟩,hx'⟩

theorem measurable_countableBinaryNullCover : Measurable countableBinaryNullCover := by
  apply measurable_pi_iff.mpr
  intro bit
  apply measurable_to_bool
  unfold countableBinaryNullCover
  cases Encodable.decode (α := ℕ × List Bool) bit with
  | none => simp
  | some row =>
    obtain ⟨k,p⟩ := row
    have hSet : {codes : ℕ → ℕ → Bool | decide (∃ i, BinaryCoverValid (codes i) ∧
        binaryCoverActive (codes i) (k+i+1) p) = true} =
        ⋃ i : ℕ, (fun codes => codes i) ⁻¹' ({c | BinaryCoverValid c} ∩ {c | binaryCoverActive c (k+i+1) p}) := by
      ext codes
      simp only [mem_setOf_eq,decide_eq_true_eq,mem_iUnion,mem_preimage,mem_inter_iff]
    change MeasurableSet {codes : ℕ → ℕ → Bool | decide (∃ i, BinaryCoverValid (codes i) ∧
        binaryCoverActive (codes i) (k+i+1) p) = true}
    rw [hSet]
    exact MeasurableSet.iUnion (fun i =>
      (measurableSet_binaryCoverValid.inter (measurableSet_binaryCoverActive _ _)).preimage (measurable_pi_apply i))

end
end LeanPapers.DirectSums.Risk
