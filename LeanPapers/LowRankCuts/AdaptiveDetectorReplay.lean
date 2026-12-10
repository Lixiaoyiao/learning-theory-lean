import LeanPapers.LowRankCuts.AdaptiveDetectorHybrid
import LeanPapers.LowRankCuts.EnergySampling

/-! Conditional replay of both forced labels using the same finite random tape. -/

namespace LeanPapers.LowRankCuts.AdaptiveDetector

open LeanPapers.DirectSums.Risk (Law)
open scoped BigOperators Classical

variable {Ω H Seed : Type*} [Fintype Ω] [Fintype H] [Fintype Seed]

/-- A query seed, a fair label, and a fresh update seed. -/
abbrev FairReplayDraw (Seed : Type*) := Seed × Bool × Seed

/-- Replay the first `n` steps on a tape of length `k`. Each future query
depends on the replayed state and its stored query seed. -/
def replayState (D : AdaptiveDetector Ω H Seed) :
    (n k i : ℕ) → n ≤ k → H → Samples (FairReplayDraw Seed) k → H
  | 0, _, _, _, h, _ => h
  | n+1, 0, _, hk, _, _ => False.elim (by omega)
  | n+1, k+1, i, hk, h, tape =>
    let d := tape.1
    let x := D.query i h d.1
    D.replayState n k (i+1) (Nat.le_of_succ_le_succ hk) (D.advance i h x d.2.1 d.2.2) tape.2

/-- The saved seed for the forced update, plus a common continuation tape. -/
abbrev ReplayTape (Seed : Type*) (q : ℕ) := Seed × Samples (FairReplayDraw Seed) q

noncomputable section

theorem expect_prod_joint {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) (f : X × Y → ℝ) :
    (p.prod q).expect f = p.expect (fun x => q.expect (fun y => f (x,y))) := by
  simp only [Law.expect, Law.prod, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]

def fairReplayDrawLaw (D : AdaptiveDetector Ω H Seed) : Law (FairReplayDraw Seed) :=
  D.coins.prod ((signedLabelLaw 0 (by simp)).prod D.coins)

def replayTapeLaw (D : AdaptiveDetector Ω H Seed) (q : ℕ) : Law (ReplayTape Seed q) :=
  D.coins.prod (sampleLaw D.fairReplayDrawLaw q)

theorem replayState_expect (D : AdaptiveDetector Ω H Seed) (n k i : ℕ) (hk : n ≤ k) (h : H) :
    (sampleLaw D.fairReplayDrawLaw k).expect
      (fun tape => D.acceptScore (D.replayState n k i hk h tape)) = D.fairSuffix n i h := by
  induction n generalizing k i h with
  | zero =>
    simp only [replayState, fairSuffix, Law.expect_const]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change (D.fairReplayDrawLaw.prod (sampleLaw D.fairReplayDrawLaw k)).expect
        (fun t => D.acceptScore (D.replayState n k (i+1) (Nat.le_of_succ_le_succ hk)
          (D.advance i h (D.query i h t.1.1) t.1.2.1 t.1.2.2) t.2)) = _
      rw [expect_prod_joint]
      simp_rw [ih]
      rw [show D.fairSuffix (n+1) i h =
        (D.roundLaw (SignedMeanOracle.fair Ω) i h).expect (D.fairSuffix n (i+1)) from rfl]
      unfold fairReplayDrawLaw roundLaw queryLaw
      simp only [expect_prod_joint, Law.expect_mix, Law.expect_map,Function.comp_def]
      rfl

def replayForcedScore (D : AdaptiveDetector Ω H Seed) (q i : ℕ)
    (h : H) (x : Ω) (b : Bool) (tape : ReplayTape Seed q) : ℝ :=
  D.acceptScore (D.replayState (q-(i+1)) q (i+1) (Nat.sub_le _ _)
    (D.advance i h x b tape.1) tape.2)

/-- Both labels replay with the same update seed and continuation tape.
The marginal distribution in each branch is the required fair run. -/
def pairedReplay (D : AdaptiveDetector Ω H Seed) (q i : ℕ)
    (h : H) (x : Ω) (tape : ReplayTape Seed q) : ℝ :=
  (D.replayForcedScore q i h x true tape-D.replayForcedScore q i h x false tape)/2

theorem replayForcedScore_expect (D : AdaptiveDetector Ω H Seed) (q i : ℕ)
    (h : H) (x : Ω) (b : Bool) :
    (D.replayTapeLaw q).expect (D.replayForcedScore q i h x b) = D.forcedTail q i h x b := by
  unfold replayTapeLaw replayForcedScore forcedTail
  rw [expect_prod_joint]
  simp_rw [replayState_expect]

theorem pairedReplay_expect (D : AdaptiveDetector Ω H Seed) (q i : ℕ) (h : H) (x : Ω) :
    (D.replayTapeLaw q).expect (D.pairedReplay q i h x) = D.forcedTailDifference q i h x := by
  have he (t : ReplayTape Seed q) : D.pairedReplay q i h x t =
      (1/2)*(D.replayForcedScore q i h x true t-D.replayForcedScore q i h x false t) := by
    unfold pairedReplay
    ring
  rw [funext he,Law.expect_mul_left,Law.expect_sub]
  simp only [replayForcedScore_expect,forcedTailDifference]
  ring

omit [Fintype Ω] in
theorem pairedReplay_bounded (D : AdaptiveDetector Ω H Seed) (q i : ℕ) (h : H) (x : Ω)
    (t : ReplayTape Seed q) : |D.pairedReplay q i h x t| ≤ 1 := by
  unfold pairedReplay replayForcedScore acceptScore
  split <;> split <;> norm_num

theorem forcedTailDifference_bounded (D : AdaptiveDetector Ω H Seed) (q i : ℕ) (h : H) (x : Ω) :
    |D.forcedTailDifference q i h x| ≤ 1 := by
  rw [← D.pairedReplay_expect]
  apply abs_le.mpr
  constructor
  · simpa only [Law.expect_const] using
      (D.replayTapeLaw q).expect_mono (fun t => (abs_le.mp (D.pairedReplay_bounded q i h x t)).1)
  · exact (D.replayTapeLaw q).expect_le_one _ (fun t => (abs_le.mp (D.pairedReplay_bounded q i h x t)).2)

end
end LeanPapers.LowRankCuts.AdaptiveDetector
