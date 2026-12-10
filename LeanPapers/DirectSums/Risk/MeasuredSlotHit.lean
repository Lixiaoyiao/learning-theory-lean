import LeanPapers.DirectSums.Risk.QuantitativeMeasurableForward

/-! Pointwise and measured comparison of finite-slot hits with full labels. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {A Y : Type*} [Fintype A]

private theorem decodedMass_eq_of_positiveSlot (labels : A → Y) (p : Law A)
    (hI : Set.InjOn labels {a | 0 < p.mass a}) (a : A) (ha : 0 < p.mass a) :
    decodedMenuMass labels p (labels a) = p.mass a := by
  have he (b : A) : (if labels b = labels a then p.mass b else 0) = (if b = a then p.mass a else 0) := by
    by_cases hb : b = a
    · simp [hb]
    · by_cases hf : labels b = labels a
      · have hz : p.mass b = 0 := le_antisymm (le_of_not_gt (fun hn => hb (hI hn ha hf))) (p.mass_nonneg _)
        simp [hb,hf,hz]
      · simp [hb,hf]
  simp only [decodedMenuMass]
  simp_rw [he]
  simp

/-- The selected active slot has the full decoded probability of its label.
Consequently the penalized hit can be expressed directly in terms of the
observable menu probability. -/
theorem retainedSlotHit_eq_decodedMass (γ : ℝ) (labels : A → Y) (p : Law A)
    (hI : Set.InjOn labels {a | 0 < p.mass a}) (f y : Y) :
    retainedSlotHit γ labels p f y =
      if f = y ∧ 0 < decodedMenuMass labels p y then slotPenalty γ (decodedMenuMass labels p y) else 0 := by
  let test (a : A) := decide (0 < p.mass a ∧ labels a = y)
  change (if h : ∃ a, test a = true then some (Classical.choose h) else none).elim 0
    (fun a => if f = labels a then slotPenalty γ (p.mass a) else 0) = _
  by_cases h : ∃ a, test a = true
  · let a := Classical.choose h
    have ha : 0 < p.mass a ∧ labels a = y := of_decide_eq_true (Classical.choose_spec h)
    rw [dif_pos h]
    change (if f = labels a then slotPenalty γ (p.mass a) else 0) = _
    have hMass : decodedMenuMass labels p y = p.mass a :=
      ha.2 ▸ decodedMass_eq_of_positiveSlot labels p hI a ha.1
    simp [ha.2,hMass,ha.1]
  · have hZero : decodedMenuMass labels p y = 0 := by
      unfold decodedMenuMass
      apply Finset.sum_eq_zero
      intro a _
      by_cases he : labels a = y
      · have hz : p.mass a = 0 := le_antisymm
          (le_of_not_gt (fun ha => h ⟨a,decide_eq_true ⟨ha,he⟩⟩)) (p.mass_nonneg _)
        simp [he,hz]
      · simp [he]
    simp [dif_neg h,hZero]

/-- Correct labels that the finite menu missed. -/
def slotOmittedHit (labels : A → Y) (p : Law A) (f y : Y) : ℝ :=
  if f = y ∧ decodedMenuMass labels p y = 0 then 1 else 0

/-- The inverse-weight term on correct retained labels. -/
def slotWeightedHit (labels : A → Y) (p : Law A) (f y : Y) : ℝ :=
  if f = y ∧ 0 < decodedMenuMass labels p y then (decodedMenuMass labels p y) ^ (-(1/8 : ℝ)) else 0

theorem decodedMenuMass_nonneg (labels : A → Y) (p : Law A) (y : Y) :
    0 ≤ decodedMenuMass labels p y := by
  unfold decodedMenuMass
  exact Finset.sum_nonneg (fun _ _ => by split <;> simp [p.mass_nonneg])

theorem decodedMenuMass_le_one (labels : A → Y) (p : Law A) (y : Y) :
    decodedMenuMass labels p y ≤ 1 := by
  unfold decodedMenuMass
  rw [← p.sum_mass]
  exact Finset.sum_le_sum (fun _ _ => by split <;> simp [p.mass_nonneg])

/-- Original comparator accuracy is bounded by the penalized retained hit
plus the omitted and inverse-weight terms. -/
theorem comparatorHit_le_retainedSlotHit_add (γ : ℝ) (labels : A → Y) (p : Law A)
    (hI : Set.InjOn labels {a | 0 < p.mass a}) (f y : Y) :
    1 - error f y ≤ retainedSlotHit γ labels p f y + slotOmittedHit labels p f y +
      γ * slotWeightedHit labels p f y := by
  rw [retainedSlotHit_eq_decodedMass γ labels p hI]
  unfold slotOmittedHit slotWeightedHit
  by_cases hfy : f = y
  · rcases (decodedMenuMass_nonneg labels p y).eq_or_lt with hh | hh
    · simp [error,hfy,← hh]
    · simp only [error,hfy,if_true,sub_zero,true_and,hh,if_false,hh.ne',add_zero,slotPenalty]
      linarith only [le_max_right (0 : ℝ) (1 - γ * (decodedMenuMass labels p y) ^ (-(1/8 : ℝ)))]
  · simp [error,hfy]

end LeanPapers.DirectSums.Risk
