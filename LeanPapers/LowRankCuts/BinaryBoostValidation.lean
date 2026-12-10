import LeanPapers.LowRankCuts.BinaryBoostScore

/-! Validation of a binary weak score against the current boosting residual. -/

namespace LeanPapers.LowRankCuts

variable {Ω : Type*}

def binaryBoostResidual {w : ℕ} (η : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (x : Ω) : BinaryWork (BinaryFraction w) :=
  let prev := binaryEvaluateScore η program x
  let g := binaryResidualAt (f x) prev.value
  ⟨g.value, prev.gates + g.gates⟩

theorem binaryBoostResidual_spec {w p G : ℕ} (η : BinaryFraction w) (hη : η.Valid)
    (hηp : RationalWordFits p η.interpret) (hp : 2 ≤ p) (hw : fractionWidth (fractionWidth p) ≤ w)
    (program : List (BinaryScoreMove Ω w)) (hm : ∀ m ∈ program, m.Fits p G)
    (hscore : ∀ suffix, suffix <:+ program → ∀ x,
      RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x))
    (f : Ω → BinaryFraction w) (x : Ω) (hf : (f x).Valid) (hfp : RationalWordFits p (f x).interpret) :
    let a := evaluateRationalScore η.interpret (program.map BinaryScoreMove.erase)
    (binaryBoostResidual η program f x).value.Valid ∧
      (binaryBoostResidual η program f x).value.interpret = rationalResidual (fun x => (f x).interpret) a x ∧
      (binaryBoostResidual η program f x).gates ≤ program.length * binaryScoreMoveGateBound w G +
        2 * registerOperationGateBound w := by
  let prev := binaryEvaluateScore η program x
  obtain ⟨hv, he, hg⟩ := binaryEvaluateScore_spec η hη hηp hp hw program hm hscore x
  obtain ⟨hrv, hre, hrg⟩ := binaryResidualAt_spec (f x) prev.value hf hv hfp
    (he.symm ▸ hscore program List.suffix_rfl x) hp hw
  exact ⟨hrv, hre.trans (congrArg (fun a => ((f x).interpret - a) / 2) he), Nat.add_le_add hg hrg⟩

def binaryValidationSample {w : ℕ} (η : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (move : BinaryScoreMove Ω w) (x : Ω) : BinaryWork (BinaryFraction w) :=
  let prev := binaryEvaluateScore η program x
  let g := binaryResidualAt (f x) prev.value
  let dir := move.direction prev.value x
  let out := binaryProductWork g dir
  ⟨out.value, prev.gates + out.gates⟩

def binaryValidationSampleBound (length w G : ℕ) : ℕ :=
  length * binaryScoreMoveGateBound w G +
    (2 * registerOperationGateBound w + (G + (binaryComparisonGateBound w + 2)) +
      registerOperationGateBound w)

theorem binaryValidationSample_spec {w p G : ℕ} (η : BinaryFraction w) (hη : η.Valid)
    (hηp : RationalWordFits p η.interpret) (hp : 2 ≤ p) (hw : fractionWidth (fractionWidth p) ≤ w)
    (program : List (BinaryScoreMove Ω w)) (hm : ∀ m ∈ program, m.Fits p G)
    (hscore : ∀ suffix, suffix <:+ program → ∀ x,
      RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x))
    (f : Ω → BinaryFraction w) (x : Ω) (hf : (f x).Valid) (hfp : RationalWordFits p (f x).interpret)
    (move : BinaryScoreMove Ω w) (hmv : move.Fits p G)
    (hprod : let a := evaluateRationalScore η.interpret (program.map BinaryScoreMove.erase)
      RationalWordFits w (rationalResidual (fun x => (f x).interpret) a x * move.erase.direction a x)) :
    let a := evaluateRationalScore η.interpret (program.map BinaryScoreMove.erase)
    (binaryValidationSample η program f move x).value.Valid ∧
      (binaryValidationSample η program f move x).value.interpret =
        rationalResidual (fun x => (f x).interpret) a x * move.erase.direction a x ∧
      (binaryValidationSample η program f move x).gates ≤ binaryValidationSampleBound program.length w G := by
  let prev := binaryEvaluateScore η program x
  let a := evaluateRationalScore η.interpret (program.map BinaryScoreMove.erase)
  obtain ⟨hv, he, hg⟩ := binaryEvaluateScore_spec η hη hηp hp hw program hm hscore x
  let g := binaryResidualAt (f x) prev.value
  obtain ⟨hrv, hre, hrg⟩ := binaryResidualAt_spec (f x) prev.value hf hv hfp
    (he.symm ▸ hscore program List.suffix_rfl x) hp hw
  let dir := move.direction prev.value x
  obtain ⟨hdv, hde, _, hdg⟩ := BinaryScoreMove.direction_spec move hmv prev.value hv x hp
    (by unfold fractionWidth at hw; omega)
  have hgre : g.value.interpret = rationalResidual (fun x => (f x).interpret) a x :=
    hre.trans (congrArg (fun a => ((f x).interpret - a) / 2) he)
  have hdir : dir.value.interpret = move.erase.direction a x := by
    have hlocal : move.erase.direction (fun _ => prev.value.interpret) x = move.erase.direction a x := by
      change prev.value.interpret = a x at he
      cases move
      · rfl
      · simp only [BinaryScoreMove.erase, RationalScoreMove.direction, he]
    exact hde.trans hlocal
  have heq : g.value.interpret * dir.value.interpret =
      rationalResidual (fun x => (f x).interpret) a x * move.erase.direction a x :=
    congrArg₂ HMul.hMul hgre hdir
  obtain ⟨hov, hoe, hog⟩ := binaryProductWork_spec g dir hrv hdv (heq.symm ▸ hprod)
  exact ⟨hov, hoe.trans heq, Nat.add_le_add hg (hog.trans (Nat.add_le_add_right (Nat.add_le_add hrg hdg) _))⟩

def binaryBoostEstimate {w : ℕ} (cfg : RationalBoostParameters) (η : BinaryFraction w)
    (program : List (BinaryScoreMove Ω w)) (f : Ω → BinaryFraction w) (move : BinaryScoreMove Ω w)
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) : BinaryWork (BinaryFraction w) :=
  binaryMedianOfSampledWork w (binaryValidationSample η program f move) cfg.blockSize cfg.blocks pool

theorem binaryBoostEstimate_spec {w p G : ℕ} (cfg : RationalBoostParameters) (η : BinaryFraction w)
    (hη : η.Valid) (hηe : η.interpret = cfg.step) (hηp : RationalWordFits p η.interpret)
    (hp : 2 ≤ p) (hw : fractionWidth (fractionWidth p) ≤ w)
    (program : List (BinaryScoreMove Ω w)) (hm : ∀ m ∈ program, m.Fits p G)
    (hscore : ∀ suffix, suffix <:+ program → ∀ x,
      RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x))
    (f : Ω → BinaryFraction w) (hf : ∀ x, (f x).Valid ∧ RationalWordFits p (f x).interpret)
    (move : BinaryScoreMove Ω w) (hmv : move.Fits p G)
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) (hb : 0 < cfg.blockSize)
    {D : ℤ} (hD : 0 < D) {q : ℕ} (hcap : D ≤ (2 : ℤ) ^ q)
    (hc : let a := evaluateRationalScore η.interpret (program.map BinaryScoreMove.erase)
      ∀ x, ClearsDenominator D (rationalResidual (fun x => (f x).interpret) a x * move.erase.direction a x))
    (hg : let a := evaluateRationalScore η.interpret (program.map BinaryScoreMove.erase)
      ∀ x, |rationalResidual (fun x => (f x).interpret) a x * move.erase.direction a x| ≤ 1)
    (hW : q + unsignedBits cfg.blockSize + 1 ≤ w) :
    let a := evaluateRationalScore cfg.step (program.map BinaryScoreMove.erase)
    (binaryBoostEstimate cfg η program f move pool).value.Valid ∧
      (binaryBoostEstimate cfg η program f move pool).value.interpret =
        rationalBoostEstimate cfg (rationalResidual (fun x => (f x).interpret) a) a pool move.erase ∧
      (binaryBoostEstimate cfg η program f move pool).gates ≤
        binaryMedianSampledWorkGateBound w cfg.blockSize cfg.blocks (binaryValidationSampleBound program.length w G) := by
  let a := evaluateRationalScore η.interpret (program.map BinaryScoreMove.erase)
  let F := fun x => rationalResidual (fun x => (f x).interpret) a x * move.erase.direction a x
  have hfit (x : Ω) : RationalWordFits w (F x) := by
    have h := rationalEncodingBound_of_common_den hD hcap (hc x) (b := 0)
      (by simpa only [pow_zero] using hg x)
    exact h.wordFits_of_le (by omega) (by omega)
  have hdraw (x : Ω) := binaryValidationSample_spec η hη hηp hp hw program hm hscore f x (hf x).1 (hf x).2
    move hmv (hfit x)
  have h := binaryMedianOfSampledWork_spec w (binaryValidationSample η program f move) F
    (fun x => (hdraw x).1) (fun x => (hdraw x).2.1) hb cfg.blocks pool hD hcap hc (e := 0)
    (fun x => by simpa only [pow_zero] using hg x) (by omega) _ (fun x => (hdraw x).2.2)
  simpa only [binaryBoostEstimate, rationalBoostEstimate, F, a, hηe] using h

end LeanPapers.LowRankCuts
