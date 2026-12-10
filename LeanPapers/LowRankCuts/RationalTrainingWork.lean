import LeanPapers.LowRankCuts.BoostTrainingWork
import LeanPapers.LowRankCuts.WeakSweepWork

/-! A polynomial scalar-operation model for the staged rational trainer. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def workSpectralWeak (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1))) :
    WorkWeakSearch (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) :=
  fun g seed => workTerminalFinalize (K := rationalSweepWidth (n + 1) R ε) order g seed

def workSpectralTrain (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (f : Cube (Fin (n + 1)) → ℚ) (cfg : RationalBoostParameters) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) rounds) :
    RationalWork (WorkBoostState (Cube (Fin (n + 1)))) :=
  workBoostRun cfg (workSpectralWeak n R ε order) f rounds ⟨[], false⟩ draws

def rationalTrainerWorkPoly (n R L : ℕ) : ℕ :=
  let K := widthBound (n + 1) R L
  let M := boostRoundsBound L
  let A := weakCallsBound M
  let B := validationBlocksBound M A
  let V := validationSamplesBound L
  let D := weakEvalWorkPoly n K + 2
  let W := weakTrainWorkPoly n K (covarianceSamplesBound K) (sweepBlocksBound (n * (2 * K) ^ 2))
    (terminalSamplesBound (2 * K) L) (sweepBlocksBound (2 * K)) (M * (D + 4) + 2)
  M * (A * W + (A + 1) * (B * (V * (M * (D + 4) + D + 4) + 1) + B ^ 2 + 2))

private theorem weakEvalWorkPoly_mono {n K K' : ℕ} (hK : K ≤ K') :
    weakEvalWorkPoly n K ≤ weakEvalWorkPoly n K' := by
  unfold weakEvalWorkPoly
  gcongr

private theorem weakTrainWorkPoly_mono {n K K' m m' b b' t t' s s' C : ℕ}
    (hK : K ≤ K') (hm : m ≤ m') (hb : b ≤ b') (ht : t ≤ t') (hs : s ≤ s') :
    weakTrainWorkPoly n K m b t s C ≤ weakTrainWorkPoly n K' m' b' t' s' C := by
  unfold weakTrainWorkPoly prefixStageWorkPoly retainedWorkPoly jacobiRoundWorkBound
    jacobiRoundsBound jacobiDepthBound
  gcongr

/-- Given the precomputed schedule and tape, the instrumented rational trainer
returns the same stored score program and uses polynomially many scalar
rational operations and comparisons. -/
theorem rationalTrainerWork_polynomial (n R : ℕ) {ε : ℚ} (hε : 0 < ε)
    (order : Equiv.Perm (Fin (n + 1))) (f : Cube (Fin (n + 1)) → ℚ)
    (draws : RationalTrainingTape n R ε) :
    let cfg := rationalTrainingParameters ε
    let rounds := rationalTrainingRounds ε
    let run := workSpectralTrain n R ε order f cfg rounds draws
    (fun x => rationalSigned (evaluateRationalScore cfg.step run.value.erase.program x)) =
      rationalSpectralPredict n R ε order f cfg rounds draws ∧
    run.steps ≤ rationalTrainerWorkPoly n R (inverseAccuracy ε) := by
  let cfg := rationalTrainingParameters ε
  let rounds := rationalTrainingRounds ε
  let L := inverseAccuracy ε
  let K := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let K' := widthBound (n + 1) R L
  let M := boostRoundsBound L
  let A := weakCallsBound M
  let B := validationBlocksBound M A
  let V := validationSamplesBound L
  let D := weakEvalWorkPoly n K' + 2
  let C := M * (D + 4) + 2
  let W := weakTrainWorkPoly n K' (covarianceSamplesBound K') (sweepBlocksBound (n * (2 * K') ^ 2))
    (terminalSamplesBound (2 * K') L) (sweepBlocksBound (2 * K')) C
  have hK : 0 < K := by dsimp [K, rationalSweepWidth]; omega
  have hK' : K ≤ K' := rationalSweepWidth_polynomial _ _ hε L (inverseAccuracy_le ε)
  have hd : d ≤ 2 * K' := (rationalSweepTerminalDim_le n R ε).trans (Nat.mul_le_mul_left 2 hK')
  have hM : rounds ≤ M := rationalTrainingRounds_polynomial hε L (inverseAccuracy_le ε)
  have hA : cfg.weakCalls ≤ A := (rationalTrainingWeakCalls_polynomial ε).trans (by
    unfold A weakCallsBound
    gcongr)
  have hB : cfg.blocks ≤ B := (rationalTrainingBlocks_polynomial ε).trans (by
    unfold B validationBlocksBound
    gcongr)
  have hV : cfg.blockSize ≤ V := rationalTrainingBlockSize_polynomial hε L (inverseAccuracy_le ε)
  let w := workSpectralWeak n R ε order
  let w' := rationalSpectralWeak n R ε order
  have hw (g : Cube (Fin (n + 1)) → RationalWork ℚ) (s : RationalSweepSeed n R ε) (x : Cube (Fin (n + 1))) :
      ((w g s).value x).value = w' (fun x => (g x).value) s x := by
    exact congrFun (workTerminalFinalize_spec hK order g s (∑ y, (g y).steps)
      (fun z => Finset.single_le_sum (f := fun y => (g y).steps)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ z))).1 x
  have hTrain (g : Cube (Fin (n + 1)) → RationalWork ℚ) (s : RationalSweepSeed n R ε)
      (hg : ∀ x, (g x).steps ≤ C) : (w g s).steps ≤ W := by
    have hh := (workTerminalFinalize_spec hK order g s C hg).2.1
    apply hh.trans
    apply weakTrainWorkPoly_mono hK'
    · apply (rationalCovarianceSamples_polynomial K).trans
      unfold covarianceSamplesBound
      gcongr
    · apply (sweepConfidenceBlocks_polynomial _).trans
      unfold sweepBlocksBound
      gcongr
    · apply (rationalTerminalSamples_polynomial d hε L (inverseAccuracy_le ε)).trans
      unfold terminalSamplesBound
      gcongr
    · apply (sweepConfidenceBlocks_polynomial d).trans
      unfold sweepBlocksBound
      gcongr
  have hEval (g : Cube (Fin (n + 1)) → RationalWork ℚ) (s : RationalSweepSeed n R ε)
      (x : Cube (Fin (n + 1))) : ((w g s).value x).steps ≤ D := by
    have h := workTerminalFinalize_spec hK order g s (∑ y, (g y).steps)
      (fun z => Finset.single_le_sum (f := fun y => (g y).steps)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ z))
    exact (h.2.2 x).trans ((weakEvalWorkPoly_mono hK').trans (Nat.le_add_right _ _))
  have hr := workBoostRun_spec cfg w w' hw f M D W (by omega : 2 ≤ D) hTrain hEval rounds
    ⟨[], false⟩ draws (by simpa using hM) (by simp)
  constructor
  · change (fun x => rationalSigned (evaluateRationalScore cfg.step
      (workBoostRun cfg w f rounds ⟨[], false⟩ draws).value.erase.program x)) = _
    rw [hr.1]
    rfl
  · apply hr.2.trans
    change rounds * (cfg.weakCalls * W + (cfg.weakCalls + 1) *
      (cfg.blocks * (cfg.blockSize * (M * (D + 4) + D + 4) + 1) + cfg.blocks ^ 2 + 2)) ≤
      M * (A * W + (A + 1) * (B * (V * (M * (D + 4) + D + 4) + 1) + B ^ 2 + 2))
    gcongr

end LeanPapers.LowRankCuts
