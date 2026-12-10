import LeanPapers.LowRankCuts.AdaptiveDetectorReplay

/-! Likelihood clipping and second moments for the paired adaptive signal. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law)
open scoped BigOperators Classical

noncomputable section

theorem average_expect_comm {X Y : Type*} [Fintype X] [Fintype Y] (p : Law Y) (f : X → Y → ℝ) :
    average (fun x => p.expect (f x)) = p.expect (fun y => average (fun x => f x y)) := by
  simp only [average,Law.expect,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset Y))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

def detectorUniformLaw (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := (Fintype.card Ω:ℝ)⁻¹
  mass_nonneg _ := by positivity
  sum_mass := by
    have h : (Fintype.card Ω:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]

theorem detectorUniformLaw_expect {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (detectorUniformLaw Ω).expect f = average f := by
  simp only [Law.expect,detectorUniformLaw,average,Finset.mul_sum]

namespace AdaptiveDetector

variable {Ω H Seed : Type*} [Fintype Ω] [Fintype H] [Fintype Seed]

/-- One stored sample contains the actual true prefix state and the tape
used to replay both continuations. -/
abbrev DetectorTrial (H Seed : Type*) (q : ℕ) := (Fin q × H) × ReplayTape Seed q

def trialLaw (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω) {q : ℕ} (hq : 0 < q) :
    Law (DetectorTrial H Seed q) :=
  (D.roundHistoryLaw g hq).prod (D.replayTapeLaw q)

def clippedTrial (D : AdaptiveDetector Ω H Seed) {q : ℕ} (T : ℝ)
    (t : DetectorTrial H Seed q) (x : Ω) : ℝ :=
  min (D.queryLikelihood t.1.1.val t.1.2 x) T *
    D.pairedReplay q t.1.1.val t.1.2 x t.2

def clippedSignal (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) (T : ℝ) (x : Ω) : ℝ :=
  (D.roundHistoryLaw g hq).expect (fun z =>
    min (D.queryLikelihood z.1.val z.2 x) T*D.forcedTailDifference q z.1.val z.2 x)

def likelihoodSecondMoment (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) : ℝ :=
  (D.roundHistoryLaw g hq).expect (fun z => l2Sq (D.queryLikelihood z.1.val z.2))

theorem clippedTrial_expect (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) (T : ℝ) (x : Ω) :
    (D.trialLaw g hq).expect (fun t => D.clippedTrial T t x) = D.clippedSignal g hq T x := by
  unfold trialLaw clippedTrial clippedSignal
  rw [expect_prod_joint]
  simp_rw [Law.expect_mul_left,pairedReplay_expect]

theorem clippedTrial_abs_le_min (D : AdaptiveDetector Ω H Seed) {q : ℕ} {T : ℝ}
    (hT : 0 ≤ T) (t : DetectorTrial H Seed q) (x : Ω) :
    |D.clippedTrial T t x| ≤ min (D.queryLikelihood t.1.1.val t.1.2 x) T := by
  have hn : 0 ≤ min (D.queryLikelihood t.1.1.val t.1.2 x) T :=
    le_min (D.queryLikelihood_nonneg _ _ _) hT
  unfold clippedTrial
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (D.pairedReplay_bounded _ _ _ _ _)

theorem clippedTrial_moment (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω) {q : ℕ}
    (hq : 0 < q) {T : ℝ} (hT : 0 ≤ T) :
    (D.trialLaw g hq).expect (fun t => l2Sq (D.clippedTrial T t)) ≤ D.likelihoodSecondMoment g hq := by
  unfold trialLaw likelihoodSecondMoment
  rw [expect_prod_joint]
  apply Law.expect_mono
  intro z
  calc
    _ ≤ (D.replayTapeLaw q).expect (fun _ => l2Sq (D.queryLikelihood z.1.val z.2)) := by
      apply Law.expect_mono
      intro tape
      unfold l2Sq
      apply average_mono
      intro x
      rw [← sq_abs (D.clippedTrial T (z,tape) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((D.clippedTrial_abs_le_min hT (z,tape) x).trans (min_le_left _ _)) 2
    _ = _ := Law.expect_const _ _

/-- The loss in correlation caused by likelihood clipping is at most the
uncapped second moment divided by the cap. -/
theorem clippedSignal_correlation_loss (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) {T : ℝ} (hT : 0 < T) :
    correlation g.mean (D.meanSignal g hq) - correlation g.mean (D.clippedSignal g hq T) ≤
      D.likelihoodSecondMoment g hq / T := by
  let P := D.roundHistoryLaw g hq
  let likelihood (z : Fin q × H) := D.queryLikelihood z.1.val z.2
  let B (z : Fin q × H) := D.forcedTailDifference q z.1.val z.2
  have heq (x : Ω) :
      g.mean x * D.meanSignal g hq x - g.mean x * D.clippedSignal g hq T x =
        P.expect (fun z => g.mean x*B z x*(likelihood z x-min (likelihood z x) T)) := by
    unfold meanSignal clippedSignal
    rw [← mul_sub,← Law.expect_sub,← Law.expect_mul_left]
    congr 1
    funext z
    dsimp only [B,likelihood]
    ring
  have hpt (x : Ω) (z : Fin q × H) :
      g.mean x*B z x*(likelihood z x-min (likelihood z x) T) ≤ (likelihood z x)^2/T := by
    have hu : g.mean x*B z x ≤ 1 := by
      calc
        _ ≤ |g.mean x*B z x| := le_abs_self _
        _ ≤ 1*1 := by
          rw [abs_mul]
          exact mul_le_mul (g.bounded x) (D.forcedTailDifference_bounded _ _ _ _) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc
      _ ≤ 1*(likelihood z x-min (likelihood z x) T) :=
        mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (min_le_left _ _))
      _ ≤ _ := by rw [one_mul]; exact likelihood_clipping_loss hT
  unfold correlation likelihoodSecondMoment
  rw [←average_sub]
  simp_rw [heq]
  calc
    _ ≤ average (fun x => P.expect (fun z => (likelihood z x)^2/T)) :=
      average_mono (fun x => P.expect_mono (hpt x))
    _ = _ := by
      rw [average_expect_comm]
      simp only [div_eq_mul_inv,mul_comm _ T⁻¹,average_const_mul,Law.expect_mul_left,l2Sq,P,likelihood]

end AdaptiveDetector
end
end LeanPapers.LowRankCuts
