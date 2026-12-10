import LeanPapers.DirectSums.Risk.StoppedTraceResidual

/-! The centered sequential scores satisfy the stopped process's residual hypotheses. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Ω I Y G : Type*} [Fintype Ω] [Fintype I] [Fintype Y] [Nonempty Y]

omit [Fintype I] [Nonempty Y] in
private theorem expect_some_elim (q : Law Ω) (hit : Ω → Option Y) (f : Y → ℝ) :
    q.expect (fun a => (hit a).elim 0 f) = ∑ y, (q.map hit).mass (some y) * f y := by
  change q.expect ((fun a : Option Y => a.elim 0 f) ∘ hit) = _
  rw [← Law.expect_map q hit (fun a => a.elim 0 f), Law.expect, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, mul_zero, zero_add]

omit [Fintype Ω] [Fintype I] [Nonempty Y] in
private theorem stageCharge_mixHitLaws (g u : Law Y) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (a : Option Y) : stageCharge (mixHitLaws g u δ hδ hδ') a =
      (1-δ)*stageCharge g a + δ*stageCharge u a := by
  cases a <;> simp [stageCharge, mixHitLaws]

omit [Fintype Ω] [Fintype I] in
private theorem maxLabelMass_nonneg (q : Law (Option Y)) : 0 ≤ maxLabelMass q :=
  (q.mass_nonneg _).trans (mass_le_maxLabelMass q (Classical.choice ‹Nonempty Y›))

omit [Fintype I] [Fintype Y] [Nonempty Y] in
private theorem condition_mass_pos_imp (p : Law Ω) (S : Ω → Prop) (a : Ω)
    (ha : 0 < (p.condition S).mass a) : 0 < p.mass a := by
  by_cases hS : 0 < p.eventMass S
  · have h := p.condition_mass_mul S a
    rw [if_pos (p.condition_event_of_mass_pos S hS a ha)] at h
    exact (mul_pos hS ha).trans_eq h
  · simpa [Law.condition, hS] using ha

/-- The residual of the exact hit-minus-baseline score after the selected centered prediction. -/
def centeredHitResidual (q : Law (Option Y)) (label hit : Option Y) (g : Law Y) : ℝ :=
  hit.elim 0 (fun _ => 1) - maxLabelMass q - centeredStageScore q g label

/-- The finite sequential-centering residual is certified for the actual stopping
recurrence. A fixed uniform prediction has zero centered charge on a realizable path. -/
theorem expected_centered_stoppedTrace_residual_le (p : Law Ω) {C : ℕ → Finset G}
    (rep : ∀ j, Ω → ↥(C j)) (prior : Ω → I → Law (Option Y))
    (label hit : Ω → I → Option Y) (hlabel : ∀ a i y, hit a i = some y → label a i = some y)
    (hpos : ∀ a i, 0 < p.mass a → 0 < (prior a i).mass (label a i)) (uniform : I → Law Y)
    (huniform : ∀ a i, 0 < p.mass a → centeredStageScore (prior a i) (uniform i) (label a i) = 0) (J : ℕ) :
    let b a i := maxLabelMass (prior a i)
    let hb : ∀ a i, 0 ≤ b a i := fun a i => maxLabelMass_nonneg (prior a i)
    p.expect (fun a => ∑ i, centeredHitResidual (prior a i) (label a i) (hit a i)
      (stoppedTraceState p rep hit b hb uniform J (tracePrefixSelect rep J a) i).predict) ≤
      (p.map (tracePrefixSelect rep J)).expect (fun u => ∑ i,
        Real.sqrt (conditionalHitConflict (tracePrefixLaw p rep J u) (fun a => hit a i))) := by
  let b a i := maxLabelMass (prior a i)
  let hb : ∀ a i, 0 ≤ b a i := fun a i => maxLabelMass_nonneg (prior a i)
  let R (a : Ω) (i : I) := centeredHitResidual (prior a i) (label a i) (hit a i)
  apply expected_stoppedTrace_residual_le p rep hit b hb uniform R _ _ _ _ J
  · intro a i g δ hδ hδ'
    have hcharge : stageCharge (mixHitLaws g (uniform i) δ hδ hδ') =
        fun l => (1-δ)*stageCharge g l + δ*stageCharge (uniform i) l :=
      funext (stageCharge_mixHitLaws g (uniform i) δ hδ hδ')
    unfold R centeredHitResidual centeredStageScore
    rw [hcharge]
    simp only [Law.expect_add, Law.expect_mul_left]
    ring
  · intro j u i g
    let q := tracePrefixLaw p rep j u
    have hpoint (a : Ω) : R a i g ≤ (hit a i).elim 0 (fun y => 1 - g.mass y) := by
      cases he : hit a i with
      | none =>
        simpa only [R, centeredHitResidual, he, Option.elim_none, Bool.false_eq_true, if_false] using
          centeredStageScore_residual (prior a i) g (label a i) false
      | some y =>
        have hl := hlabel a i y he
        simpa only [R, centeredHitResidual, he, hl, Option.elim_some, if_true, stageCharge] using
          centeredStageScore_residual (prior a i) g (some y) true
    apply (q.expect_mono hpoint).trans_eq
    rw [expect_some_elim, hitResidual, hitTotal, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  · intro j u i
    let q := tracePrefixLaw p rep j u
    have he (a : Ω) (ha : 0 < q.mass a) : R a i (uniform i) = (hit a i).elim 0 (fun _ => 1) - b a i := by
      simp only [R, centeredHitResidual, huniform a i (condition_mass_pos_imp p _ a ha), sub_zero, b]
    change q.expect (fun a => R a i (uniform i)) ≤ _
    apply (q.expect_mono_of_mass_pos (fun a ha => (he a ha).le)).trans_eq
    simp only [Law.expect_sub, expect_some_elim, mul_one, hitTotal]
    rfl
  · intro j u i hz
    let q := tracePrefixLaw p rep j u
    have hb_zero (a : Ω) (ha : 0 < q.mass a) : b a i = 0 := by
      have he := Finset.single_le_sum (f := fun a' => q.mass a' * b a' i)
        (fun a' _ => mul_nonneg (q.mass_nonneg a') (hb a' i)) (Finset.mem_univ a)
      change q.mass a * b a i ≤ q.expect (fun a' => b a' i) at he
      have hz' : q.expect (fun a' => b a' i) = 0 := hz
      rw [hz'] at he
      exact le_antisymm (nonpos_of_mul_nonpos_right he ha) (hb a i)
    have hnone (a : Ω) (ha : 0 < q.mass a) : hit a i = none := by
      cases hh : hit a i with
      | none => rfl
      | some y =>
        have hmax := mass_le_maxLabelMass (prior a i) y
        have hl := hpos a i (condition_mass_pos_imp p _ a ha)
        have hbi := hb_zero a ha
        rw [hlabel a i y hh] at hl
        change b a i = 0 at hbi
        change (prior a i).mass (some y) ≤ b a i at hmax
        linarith
    have hsum := expect_some_elim q (fun a => hit a i) (fun _ => 1)
    simp only [mul_one] at hsum
    change hitTotal (q.map (fun a => hit a i)) = 0
    rw [hitTotal, ← hsum]
    exact le_antisymm
      ((q.expect_mono_of_mass_pos (g := fun _ => 0) (fun a ha => by rw [hnone a ha]; exact le_rfl)).trans_eq (Law.expect_const _ _))
      (q.expect_nonneg _ (fun a => by cases hit a i <;> norm_num))

end LeanPapers.DirectSums.Risk
