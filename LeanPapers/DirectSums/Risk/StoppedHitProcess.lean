import LeanPapers.DirectSums.Risk.StoppingTower

/-! The stopped update of a coordinate's predictive vector. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Y : Type*} [Fintype Y]

def hitResidual (p : Law (Option Y)) (g : Law Y) : ℝ :=
  hitTotal p - ∑ y, p.mass (some y) * g.mass y

theorem hitTotal_nonneg (p : Law (Option Y)) : 0 ≤ hitTotal p :=
  Finset.sum_nonneg (fun y _ => p.mass_nonneg (some y))

theorem hitResidual_nonneg (p : Law (Option Y)) (g : Law Y) : 0 ≤ hitResidual p g := by
  unfold hitResidual hitTotal
  exact sub_nonneg.mpr (Finset.sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_left (g.mass_le_one y) (p.mass_nonneg (some y)) |>.trans_eq (mul_one _)))

theorem hitResidual_le_hitTotal (p : Law (Option Y)) (g : Law Y) : hitResidual p g ≤ hitTotal p := by
  unfold hitResidual
  exact sub_le_self _ (Finset.sum_nonneg (fun y _ => mul_nonneg (p.mass_nonneg _) (g.mass_nonneg _)))

theorem hitResidual_normalized (p q : Law (Option Y)) (hp : 0 < hitTotal p) :
    hitResidual q (normalizedHit p hp) = crossHitConflict p q / hitTotal p := by
  have hs : (∑ y, q.mass (some y) * (normalizedHit p hp).mass y) =
      (∑ y, p.mass (some y) * q.mass (some y)) / hitTotal p := by
    simp only [normalizedHit, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hitResidual, hs, crossHitConflict, sub_div, mul_comm (hitTotal p) (hitTotal q), mul_div_cancel_right₀ _ hp.ne']

theorem hitResidual_live_le (p : Law (Option Y)) (hp : 0 < hitTotal p) :
    hitResidual p (normalizedHit p hp) ≤ Real.sqrt (crossHitConflict p p) := by
  rw [hitResidual_normalized]
  have h := expect_crossHitConflict_div_le_sqrt (Law.point false) (fun _ => p) p
  have he : (Law.point false).mix (fun _ => p) = p := by
    ext y
    change (Law.point false).expect (fun _ => p.mass y) = p.mass y
    exact Law.expect_const _ _
  simpa only [Law.expect_const] using h he

/-- Convex mixture of two predictive laws with mixing weight on the second one. -/
def mixHitLaws (g u : Law Y) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) : Law Y where
  mass y := (1-δ)*g.mass y + δ*u.mass y
  mass_nonneg y := add_nonneg (mul_nonneg (sub_nonneg.mpr hδ') (g.mass_nonneg y)) (mul_nonneg hδ (u.mass_nonneg y))
  sum_mass := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Law.sum_mass, mul_one, sub_add_cancel]

/-- A live coordinate uses its normalized hit posterior. A frozen coordinate keeps
the law held at its first stopping scale. -/
structure StoppedHitState (Y : Type*) [Fintype Y] where
  predict : Law Y
  live : Bool

def stoppedHitInitial (p : Law (Option Y)) (b : ℝ) (hb : 0 ≤ b) (uniform : Law Y) : StoppedHitState Y :=
  if h : b/4 < hitTotal p then ⟨normalizedHit p (by linarith), true⟩ else ⟨uniform, false⟩

def stoppedHitStep (p : Law (Option Y)) (b : ℝ) (hb : 0 ≤ b) (uniform : Law Y)
    (old : StoppedHitState Y) : StoppedHitState Y :=
  if old.live then
    if h : b/4 < hitTotal p then ⟨normalizedHit p (by linarith), true⟩
    else if hpos : 0 < b then
      let c := hitResidual p old.predict
      let hmix := freeze_mixture_bounds hpos (le_of_not_gt h) (hitResidual_nonneg _ _) (hitResidual_le_hitTotal _ _)
      ⟨mixHitLaws old.predict uniform (2*c/b) hmix.1 (hmix.2.1.trans (by norm_num)), false⟩
    else ⟨old.predict, false⟩
  else old

theorem stoppedHitInitial_live (p : Law (Option Y)) (b : ℝ) (hb : 0 ≤ b) (uniform : Law Y)
    (hl : (stoppedHitInitial p b hb uniform).live = true) :
    ∃ hp : 0 < hitTotal p, (stoppedHitInitial p b hb uniform).predict = normalizedHit p hp := by
  by_cases h : b/4 < hitTotal p
  · exact ⟨by linarith, by simp only [stoppedHitInitial, dif_pos h]⟩
  · simp only [stoppedHitInitial, dif_neg h, Bool.false_eq_true] at hl

theorem stoppedHitStep_live (p : Law (Option Y)) (b : ℝ) (hb : 0 ≤ b) (uniform : Law Y)
    (old : StoppedHitState Y) (hl : (stoppedHitStep p b hb uniform old).live = true) :
    ∃ hp : 0 < hitTotal p, (stoppedHitStep p b hb uniform old).predict = normalizedHit p hp := by
  by_cases ho : old.live = true
  · by_cases h : b/4 < hitTotal p
    · exact ⟨by linarith, by simp only [stoppedHitStep, if_pos ho, dif_pos h]⟩
    · by_cases hp : 0 < b <;> simp [stoppedHitStep, ho, h, hp] at hl
  · simp [stoppedHitStep, ho] at hl

theorem stoppedHitStep_of_frozen (p : Law (Option Y)) (b : ℝ) (hb : 0 ≤ b) (uniform : Law Y)
    (old : StoppedHitState Y) (ho : old.live = false) : stoppedHitStep p b hb uniform old = old := by
  simp [stoppedHitStep, ho]

/-- The first freeze suppresses an affine conditional residual satisfying the paper's
simplex and uniform-vector bounds. -/
theorem stoppedHitStep_firstFreeze_residual_le (p : Law (Option Y)) (b : ℝ) (hb : 0 ≤ b)
    (uniform : Law Y) (old : StoppedHitState Y) (ho : old.live = true)
    (hstop : (stoppedHitStep p b hb uniform old).live = false)
    (hzero : b = 0 → hitTotal p = 0) (R : Law Y → ℝ)
    (hR : ∀ g, R g ≤ hitResidual p g) (huniform : R uniform ≤ hitTotal p - b)
    (haffine : ∀ δ hδ hδ', R (mixHitLaws old.predict uniform δ hδ hδ') =
      (1-δ)*R old.predict + δ*R uniform) :
    R (stoppedHitStep p b hb uniform old).predict ≤ 0 := by
  by_cases h : b/4 < hitTotal p
  · simp only [stoppedHitStep, if_pos ho, dif_pos h, Bool.true_eq_false] at hstop
  · by_cases hpos : 0 < b
    · have hc₀ := hitResidual_nonneg p old.predict
      have hcv := hitResidual_le_hitTotal p old.predict
      have hmix := freeze_mixture_bounds hpos (le_of_not_gt h) hc₀ hcv
      simp only [stoppedHitStep, if_pos ho, dif_neg h, dif_pos hpos, haffine]
      apply le_trans _ hmix.2.2.1
      exact add_le_add (mul_le_mul_of_nonneg_left (hR old.predict) (by linarith [hmix.2.1]))
        (mul_le_mul_of_nonneg_left huniform hmix.1)
    · have hz : b = 0 := le_antisymm (le_of_not_gt hpos) hb
      simp only [stoppedHitStep, if_pos ho, dif_neg h, dif_neg hpos]
      exact (hR old.predict).trans ((hitResidual_le_hitTotal p old.predict).trans_eq (hzero hz))

/-- Every transition, including the first freeze, is controlled by the cross-layer
conflict divided by the previous hit mass. -/
theorem stoppedHitStep_variance (p q : Law (Option Y)) (b : ℝ) (hb : 0 ≤ b) (uniform : Law Y)
    (old : StoppedHitState Y) (hOld : old.live = true → ∃ hp : 0 < hitTotal p, old.predict = normalizedHit p hp) :
    b * (∑ y, ((stoppedHitStep q b hb uniform old).predict.mass y - old.predict.mass y)^2) ≤
      8 * (crossHitConflict p q / hitTotal p) := by
  have hc : 0 ≤ crossHitConflict p q / hitTotal p := div_nonneg (crossHitConflict_nonneg _ _) (hitTotal_nonneg _)
  by_cases ho : old.live = true
  · obtain ⟨hp, hpred⟩ := hOld ho
    by_cases h : b/4 < hitTotal q
    · simp only [stoppedHitStep, if_pos ho, dif_pos h, hpred]
      have he := normalizedHit_update_variance p q hp (show 0 < hitTotal q by linarith) b (by linarith)
      rwa [mul_div_assoc] at he
    · by_cases hpos : 0 < b
      · let c := hitResidual q old.predict
        have hupdate (y : Y) : (stoppedHitStep q b hb uniform old).predict.mass y =
            (1-2*c/b)*old.predict.mass y + (2*c/b)*uniform.mass y := by
          simp only [stoppedHitStep, if_pos ho, dif_neg h, dif_pos hpos, mixHitLaws, c]
        have he := frozenHit_update_variance old.predict uniform (stoppedHitStep q b hb uniform old).predict
          hpos (le_of_not_gt h) (hitResidual_nonneg _ _) (hitResidual_le_hitTotal _ _) hupdate
        have hce : c = crossHitConflict p q / hitTotal p := by
          unfold c
          rw [hpred, hitResidual_normalized]
        linarith
      · simpa [stoppedHitStep, ho, h, hpos] using mul_nonneg (show 0 ≤ (8 : ℝ) by norm_num) hc
  · simpa [stoppedHitStep, ho] using mul_nonneg (show 0 ≤ (8 : ℝ) by norm_num) hc

end LeanPapers.DirectSums.Risk
