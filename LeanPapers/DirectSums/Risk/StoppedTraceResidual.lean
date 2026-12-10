import LeanPapers.DirectSums.Risk.StoppedTracePrefixes

/-! Terminal residual of the coordinatewise stopping rule. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace Law

/-- Disintegrate a path-dependent function at the prefix that selects it. -/
theorem expect_prefix_function {Ω P : Type*} [Fintype Ω] [Fintype P] (p : Law Ω) (pre : Ω → P)
    (f : P → Ω → ℝ) : p.expect (fun a => f (pre a) a) =
      (p.map pre).expect (fun u => (p.condition (fun a => pre a = u)).expect (f u)) := by
  conv_lhs => rw [← mix_condition_map p pre, expect_mix]
  have h (u : P) (hu : 0 < (p.map pre).mass u) :
      (p.condition (fun a => pre a = u)).expect (fun a => f (pre a) a) =
        (p.condition (fun a => pre a = u)).expect (f u) := by
    let q := p.condition (fun a => pre a = u)
    have hpre (a : Ω) (ha : 0 < q.mass a) : pre a = u :=
      p.condition_event_of_mass_pos _ (by rwa [eventMass_eq_sum]) a ha
    exact le_antisymm (q.expect_mono_of_mass_pos (fun a ha => by rw [hpre a ha]))
      (q.expect_mono_of_mass_pos (fun a ha => by rw [hpre a ha]))
  exact le_antisymm ((p.map pre).expect_mono_of_mass_pos (fun u hu => (h u hu).le))
    ((p.map pre).expect_mono_of_mass_pos (fun u hu => (h u hu).ge))

end Law

variable {Ω I Y G : Type*} [Fintype Ω] [Fintype I] [Fintype Y]

/-- Frozen coordinates have nonpositive expected terminal residual. Live coordinates
are controlled by the square root of the conditional hit conflict. -/
theorem expected_stoppedTrace_residual_le (p : Law Ω) {C : ℕ → Finset G} (rep : ∀ j, Ω → ↥(C j))
    (hit : Ω → I → Option Y) (baseline : Ω → I → ℝ) (hb : ∀ a i, 0 ≤ baseline a i)
    (uniform : I → Law Y) (R : Ω → I → Law Y → ℝ)
    (haffine : ∀ a i g δ hδ hδ', R a i (mixHitLaws g (uniform i) δ hδ hδ') = (1-δ)*R a i g + δ*R a i (uniform i))
    (hdom : ∀ j u i g, (tracePrefixLaw p rep j u).expect (fun a => R a i g) ≤
       hitResidual ((tracePrefixLaw p rep j u).map (fun a => hit a i)) g)
    (hunif : ∀ j u i, (tracePrefixLaw p rep j u).expect (fun a => R a i (uniform i)) ≤
       hitTotal ((tracePrefixLaw p rep j u).map (fun a => hit a i)) - (tracePrefixLaw p rep j u).expect (fun a => baseline a i))
    (hzero : ∀ j u i, (tracePrefixLaw p rep j u).expect (fun a => baseline a i) = 0 →
       hitTotal ((tracePrefixLaw p rep j u).map (fun a => hit a i)) = 0) (J : ℕ) :
    p.expect (fun a => ∑ i, R a i (stoppedTraceState p rep hit baseline hb uniform J (tracePrefixSelect rep J a) i).predict) ≤
      (p.map (tracePrefixSelect rep J)).expect (fun u => ∑ i,
        Real.sqrt (conditionalHitConflict (tracePrefixLaw p rep J u) (fun a => hit a i))) := by
  let s := stoppedTraceState p rep hit baseline hb uniform
  let pre := tracePrefixSelect rep
  let q := tracePrefixLaw p rep
  let fr (j : ℕ) (u : TraceCoverPrefix C j) (i : I) (a : Ω) :=
    if (s j u i).live then 0 else R a i (s j u i).predict
  let li (j : ℕ) (u : TraceCoverPrefix C j) (i : I) (a : Ω) :=
    if (s j u i).live then R a i (s j u i).predict else 0
  have hfreeze (j : ℕ) (i : I) : p.expect (fun a => fr j (pre j a) i a) ≤ 0 := by
    induction j with
    | zero =>
      rw [Law.expect_prefix_function p (pre 0) (fun u a => fr 0 u i a), ← Law.expect_const (p.map (pre 0)) 0]
      apply (p.map (pre 0)).expect_mono
      intro u
      let b := (q 0 u).expect (fun a => baseline a i)
      let t := (q 0 u).map (fun a => hit a i)
      let hbn : 0 ≤ b := (q 0 u).expect_nonneg _ (fun a => hb a i)
      let init := stoppedHitInitial t b hbn (uniform i)
      change (q 0 u).expect (fun a => if init.live then 0 else R a i init.predict) ≤ 0
      by_cases h : b/4 < hitTotal t
      · simp [init, stoppedHitInitial, h]
      · simp only [init, stoppedHitInitial, dif_neg h, Bool.false_eq_true, if_false]
        exact (hunif 0 u i).trans (by change hitTotal t - b ≤ 0; linarith only [hbn, le_of_not_gt h])
    | succ j ih =>
      have hdiff : p.expect (fun a => fr (j+1) (pre (j+1) a) i a - fr j (pre j a) i a) ≤ 0 := by
        let f (u : TraceCoverPrefix C (j+1)) (a : Ω) := fr (j+1) u i a - fr j (tracePrefixDrop j u) i a
        change p.expect (fun a => f (pre (j+1) a) a) ≤ 0
        rw [Law.expect_prefix_function p (pre (j+1)) f, ← Law.expect_const (p.map (pre (j+1))) 0]
        apply (p.map (pre (j+1))).expect_mono
        intro u
        let old := s j (tracePrefixDrop j u) i
        let t := (q (j+1) u).map (fun a => hit a i)
        let b := (q (j+1) u).expect (fun a => baseline a i)
        let hbn : 0 ≤ b := (q (j+1) u).expect_nonneg _ (fun a => hb a i)
        let new := stoppedHitStep t b hbn (uniform i) old
        change (q (j+1) u).expect (fun a => (if new.live then 0 else R a i new.predict) -
          (if old.live then 0 else R a i old.predict)) ≤ 0
        cases ho : old.live with
        | false =>
          have he : new = old := stoppedHitStep_of_frozen _ _ _ _ _ ho
          simp [he, ho]
        | true =>
          cases hn : new.live with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, if_false, if_true, sub_zero]
            apply stoppedHitStep_firstFreeze_residual_le t b hbn (uniform i) old ho hn
              (hzero (j+1) u i) (fun g => (q (j+1) u).expect (fun a => R a i g))
              (hdom (j+1) u i) (hunif (j+1) u i)
            intro δ hδ hδ'
            simp_rw [haffine, Law.expect_add, Law.expect_mul_left]
      rw [Law.expect_sub] at hdiff
      linarith
  have hlive (i : I) : p.expect (fun a => li J (pre J a) i a) ≤
      (p.map (pre J)).expect (fun u => Real.sqrt (conditionalHitConflict (q J u) (fun a => hit a i))) := by
    rw [Law.expect_prefix_function p (pre J) (fun u a => li J u i a)]
    apply (p.map (pre J)).expect_mono
    intro u
    cases ho : (s J u i).live with
    | false => simpa only [li, ho, Bool.false_eq_true, if_false, Law.expect_const] using Real.sqrt_nonneg _
    | true =>
      obtain ⟨hp, hpredict⟩ := stoppedTraceState_live p rep hit baseline hb uniform J u i ho
      change (q J u).expect (fun a => if (s J u i).live then R a i (s J u i).predict else 0) ≤ _
      simp only [ho, if_true]
      apply (hdom J u i _).trans
      change hitResidual ((q J u).map (fun a => hit a i)) (s J u i).predict ≤ _
      rw [show (s J u i).predict = normalizedHit ((q J u).map (fun a => hit a i)) hp from hpredict]
      simpa only [conditionalHitConflict, crossHitConflict, hitTotal, pow_two] using hitResidual_live_le _ hp
  rw [Law.expect_sum, Law.expect_sum]
  apply Finset.sum_le_sum
  intro i _
  have he (a : Ω) : R a i (s J (pre J a) i).predict = fr J (pre J a) i a + li J (pre J a) i a := by
    cases h : (s J (pre J a) i).live <;> simp [fr, li, h]
  change p.expect (fun a => R a i (s J (pre J a) i).predict) ≤ _
  have hE : p.expect (fun a => R a i (s J (pre J a) i).predict) =
      p.expect (fun a => fr J (pre J a) i a) + p.expect (fun a => li J (pre J a) i a) := by
    rw [← Law.expect_add]
    exact congrArg p.expect (funext he)
  rw [hE]
  exact (add_le_add (hfreeze J i) (hlive i)).trans_eq (zero_add _)

end LeanPapers.DirectSums.Risk
