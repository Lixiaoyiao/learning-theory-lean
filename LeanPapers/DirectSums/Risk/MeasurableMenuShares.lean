import LeanPapers.DirectSums.Risk.MeasurableWeightedMenuSlots

/-! The geometric stage shares and the resulting minimum mass of a retained label. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped BigOperators Classical
noncomputable section

/-- The share (2^{-(j+2)}) assigned to zero-based stage (j). -/
def measurableStageShare {J : ℕ} (j : Fin J) : ℝ := (1/2:ℝ) ^ (j.val+2)

theorem measurableStageShare_pos {J : ℕ} (j : Fin J) : 0 < measurableStageShare j :=
  pow_pos (by norm_num) _

theorem measurableStageShare_sum_le (J : ℕ) : (∑ j : Fin J, measurableStageShare j) ≤ 1/2 := by
  have H : (∑ j : Fin J, measurableStageShare j) = (1/2:ℝ) * (1-(1/2:ℝ)^J) := by
    unfold measurableStageShare
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (1/2:ℝ)^(j+2))]
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ,ih,pow_add,pow_succ (1/2:ℝ) J]
      ring
  rw [H]
  have H0 : 0 ≤ (1/2:ℝ)^J := by positivity
  linarith

/-- Width control turns the exact uniform stage share into a lower bound independent of the
actual number of retained labels. -/
theorem weightedMenuSlotLaw_label_ge_threshold
    {J Q Y : Type*} [Fintype J] {Experts : J → Type*} [∀ j, Fintype (Experts j)]
    (shares : J → ℝ) (hs : ∀ j, 0 ≤ shares j) (hhalf : ∑ j, shares j ≤ 1/2)
    (default : Y) (labels : (j : J) → Q → Experts j → Y) (L : J → Q → Finset Y)
    (q : Q) (j : J) {y : Y} (hcover : L j q ⊆ Finset.univ.image (labels j q)) (hy : y ∈ L j q)
    {α : ℝ} (hwidth : ((L j q).card : ℝ)*α ≤ 1) :
    shares j*α ≤ menuLabelMass (weightedMenuSlotLabels default labels q)
      (weightedMenuSlotLaw shares hs hhalf labels L q) y := by
  have hcard : 0 < ((L j q).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨y,hy⟩
  refine le_trans ?_ (weightedMenuSlotLaw_label_ge_share shares hs hhalf default labels L q j hcover hy)
  apply (le_div_iff₀ hcard).mpr
  simpa only [mul_assoc,mul_comm α,mul_one] using mul_le_mul_of_nonneg_left hwidth (hs j)

/-- The actual rounded decoder enjoys the geometric stage lower bound after flooring. -/
theorem exists_measurable_dyadicWeightedMenuGrid
    {J : ℕ} {Q Y : Type*} [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableEq Y]
    {Experts : Fin J → Type*} [∀ j, Fintype (Experts j)]
    (default : Y) (labels : (j : Fin J) → Q → Experts j → Y) (L : Fin J → Q → Finset Y)
    (hl : ∀ j i, Measurable (fun q => labels j q i))
    (hL : ∀ j, MeasurableSet {z : Q × Y | z.2 ∈ L j z.1})
    (hcover : ∀ j q, L j q ⊆ Finset.univ.image (labels j q))
    (α : Fin J → ℝ) (hwidth : ∀ j q, ((L j q).card : ℝ)*α j ≤ 1) (M : ℕ) :
    ∃ decode : Q → Fin M → Y, Measurable (fun qr : Q × Fin M => decode qr.1 qr.2) ∧
      (∀ q, (M:ℝ)/2-1 ≤ (Fintype.card {a : Fin M // decode q a = default}:ℝ)) ∧
      (∀ j q y, y ∈ L j q →
        (M:ℝ)*(measurableStageShare j*α j)-1 ≤ (Fintype.card {a : Fin M // decode q a = y}:ℝ)) := by
  let hs (j : Fin J) := (measurableStageShare_pos j).le
  let hhalf := measurableStageShare_sum_le J
  obtain ⟨decode,hm,hgrid⟩ := exists_measurable_weightedMenuGrid measurableStageShare hs hhalf
    default labels L hl hL M
  refine ⟨decode,hm,?_,?_⟩
  · intro q
    refine le_trans ?_ (hgrid q default)
    rw [div_eq_mul_one_div]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left
      (weightedMenuSlotLaw_default_label_lower measurableStageShare hs hhalf default labels L q)
      (Nat.cast_nonneg _)) 1
  · intro j q y hy
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (weightedMenuSlotLaw_label_ge_threshold measurableStageShare hs hhalf default labels L q j (hcover j q) hy
        (hwidth j q)) (Nat.cast_nonneg M)) 1).trans (hgrid q y)

end
end LeanPapers.DirectSums.Risk
