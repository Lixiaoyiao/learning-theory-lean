import LeanPapers.LowRankCuts.RationalTrainingWork

/-! Specialization of the polynomial scalar-work model to halfspaces. -/

namespace LeanPapers.LowRankCuts

theorem rationalHalfspaceRank_bound (n : ℕ) (hn : 0 < n) {ε : ℚ} (hε : 0 < ε) :
    rationalHalfspaceRank n ε ≤ widthBound n 1 (inverseAccuracy ε) := by
  unfold rationalHalfspaceRank widthBound
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  push_cast
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : 4 / (ε / (128*(n:ℚ)))^2 = 65536*(n:ℚ)^2*ε⁻¹^2 := by
    field_simp [hε.ne', hn']
    ring
  rw [he, mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hε.le) (inverseAccuracy_le ε) 2)
    (by positivity)

theorem rationalTrainerWorkPoly_mono (n L : ℕ) : Monotone (fun R => rationalTrainerWorkPoly n R L) := by
  intro i j h
  change rationalTrainerWorkPoly n i L ≤ rationalTrainerWorkPoly n j L
  simp only [rationalTrainerWorkPoly, widthBound, weakEvalWorkPoly, weakTrainWorkPoly, prefixStageWorkPoly,
    retainedWorkPoly, jacobiRoundsBound, jacobiDepthBound, jacobiRoundWorkBound, covarianceSamplesBound,
    sweepBlocksBound, terminalSamplesBound]
  gcongr

def halfspaceTrainerWorkPoly (n L : ℕ) : ℕ := rationalTrainerWorkPoly n (widthBound (n+1) 1 L) L

/-- For the exact rational halfspace trainer, an accuracy guarantee and
an `n, ⌈1/ε⌉` polynomial scalar-work bound hold on the same tape event.
The schedule and sample tape are supplied by the caller. -/
theorem rationalHalfspaceTrainer_probability_and_work (n : ℕ) {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool) :
    let R := rationalHalfspaceRank (n+1) ε
    let g := rationalBit ∘ f
    let cfg := rationalTrainingParameters ε
    let rounds := rationalTrainingRounds ε
    2/3 ≤ eventMass (fun draws : RationalTrainingTape n R ε =>
      let train := workSpectralTrain n R ε order g cfg rounds draws
      signedError (realCast g)
        (realCast (fun x => rationalSigned (evaluateRationalScore cfg.step train.value.erase.program x))) ≤
        sInf (signedError (realCast g) '' halfspaceClass (n+1)) + (ε:ℝ) ∧
      train.steps ≤ halfspaceTrainerWorkPoly n (inverseAccuracy ε)) := by
  let R := rationalHalfspaceRank (n+1) ε
  let g := rationalBit ∘ f
  let cfg := rationalTrainingParameters ε
  let rounds := rationalTrainingRounds ε
  let p := rationalSpectralPredict n R ε order g cfg rounds
  let train := workSpectralTrain n R ε order g cfg rounds
  have h (draws : RationalTrainingTape n R ε) := rationalTrainerWork_polynomial n R hε order g draws
  have hR : R ≤ widthBound (n+1) 1 (inverseAccuracy ε) := rationalHalfspaceRank_bound _ (Nat.succ_pos _) hε
  have hcost (draws) : (train draws).steps ≤ halfspaceTrainerWorkPoly n (inverseAccuracy ε) :=
    (h draws).2.trans (rationalTrainerWorkPoly_mono n _ hR)
  have hpred (draws) : (fun x => rationalSigned (evaluateRationalScore cfg.step (train draws).value.erase.program x)) =
      p draws := (h draws).1
  let Opt := sInf (signedError (realCast g) '' halfspaceClass (n+1)) + (ε:ℝ)
  let P (draws : RationalTrainingTape n R ε) := signedError (realCast g) (realCast (p draws)) ≤ Opt
  let W (draws : RationalTrainingTape n R ε) := signedError (realCast g)
    (realCast (fun x => rationalSigned (evaluateRationalScore cfg.step (train draws).value.erase.program x))) ≤ Opt ∧
      (train draws).steps ≤ halfspaceTrainerWorkPoly n (inverseAccuracy ε)
  change 2/3 ≤ eventMass W
  have he : W = P := by
    funext draws
    apply propext
    dsimp only [W, P]
    rw [hpred draws]
    exact and_iff_left (hcost draws)
  rw [he]
  exact rationalSpectral_halfspaces_probability hε hε' order f

end LeanPapers.LowRankCuts
