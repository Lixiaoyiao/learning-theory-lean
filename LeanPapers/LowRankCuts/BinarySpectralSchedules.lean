import LeanPapers.LowRankCuts.BinaryRetainedDimensions
import LeanPapers.LowRankCuts.BinaryConfidenceSchedule

/-! Compose the exact spectral prefix, terminal, and boosting schedules. -/

namespace LeanPapers.LowRankCuts

private def binaryTailFromCap (W j : ℕ) (cap : BinaryWord W) (num den : BinaryWord (W+1)) :
    BinaryWork (BinaryWord (W+1) × BinaryPreparedSpectralTail (W+1)) :=
  let dim := binaryTerminalDimension W cap j
  let tail := binaryPrepareSpectralTail (W+1) dim.value num den
  ⟨(dim.value,tail.value),dim.gates+tail.gates⟩

private theorem binaryTailFromCap_spec (W j : ℕ) (cap : BinaryWord W) (num den : BinaryWord (W+1))
    (hcap : 0 < binaryValue W cap) (hp : 0 < binaryValue (W+1) num)
    (hq : 0 < binaryValue (W+1) den) :
    let ε := (binaryValue (W+1) num : ℚ)/(binaryValue (W+1) den : ℚ)
    let d := 2*retainedDimension (binaryValue W cap) j
    let out := binaryTailFromCap W j cap num den
    binaryValue (W+1) out.value.1 = d ∧
      out.value.2.configuration = rationalTrainingParameters ε ∧
      binaryValue (binaryTerminalBoostScheduleWidth (W+1)) out.value.2.counts.rounds =
        rationalTrainingRounds ε ∧
      binaryValue (binaryTerminalBoostScheduleWidth (W+1)) out.value.2.counts.terminalSamples =
        rationalBlockSamples (rationalTerminalTolerance d ε) ∧
      binaryValue (W+1+5) out.value.2.terminalBlocks = sweepConfidenceBlocks d ∧
      out.gates = j*(7*(W+1)+4*W)+binaryPrepareSpectralTailGates (W+1) := by
  let term := binaryTerminalDimension W cap j
  obtain ⟨hDim,hDG⟩ := binaryTerminalDimension_spec W cap hcap j
  obtain ⟨hConfig,hRounds,hSamples,hBlocks,hTG⟩ :=
    binaryPrepareSpectralTail_spec (W+1) term.value num den hp hq
  rw [show binaryValue (W+1) term.value = _ from hDim] at hSamples hBlocks
  refine ⟨hDim,hConfig,hRounds,hSamples,hBlocks,?_⟩
  change term.gates+(binaryPrepareSpectralTail (W+1) term.value num den).gates = _
  rw [show term.gates = _ from hDG,hTG]

structure BinarySpectralSchedules (b : ℕ) where
  prefixSchedule : BinaryPreparedSpectralPrefix b
  terminalDimensionWord : BinaryWord (binarySweepScheduleWidth b+1)
  tailSchedule : BinaryPreparedSpectralTail (binarySweepScheduleWidth b+1)

private def appendSpectralTail (j b : ℕ) (prep : BinaryWork (BinaryPreparedSpectralPrefix b))
    (num den : BinaryWord (binarySweepScheduleWidth b+1)) : BinaryWork (BinarySpectralSchedules b) :=
  let W := binarySweepScheduleWidth b
  let tail := binaryTailFromCap W j prep.value.sweepWidthWord num den
  ⟨⟨prep.value,tail.value.1,tail.value.2⟩,prep.gates+tail.gates⟩

/-- Exact parameter preparation for the spectral learner, with terminal
dimension derived from the learner's own sequence of retained dimensions. -/
def binaryPrepareSpectralSchedules (j b : ℕ) (dim rank num den : BinaryWord b) :
    BinaryWork (BinarySpectralSchedules b) :=
  appendSpectralTail j b (binaryPrepareSpectralPrefix b dim rank num den)
    (binaryWiden b num (4*b+19)) (binaryWiden b den (4*b+19))

def binaryPrepareSpectralSchedulesGates (j b : ℕ) : ℕ :=
  let W := binarySweepScheduleWidth b
  binaryPrepareSpectralPrefixGates b+j*(7*(W+1)+4*W)+binaryPrepareSpectralTailGates (W+1)

private theorem appendSpectralTail_spec (j b : ℕ) (prep : BinaryWork (BinaryPreparedSpectralPrefix b))
    (num den : BinaryWord (binarySweepScheduleWidth b+1))
    (hp : 0 < binaryValue (binarySweepScheduleWidth b+1) num)
    (hq : 0 < binaryValue (binarySweepScheduleWidth b+1) den)
    (K : ℕ) (hK : binaryValue (binarySweepScheduleWidth b) prep.value.sweepWidthWord = K)
    (hPositive : 0 < K) :
    let W := binarySweepScheduleWidth b
    let ε := (binaryValue (W+1) num : ℚ)/(binaryValue (W+1) den : ℚ)
    let d := 2*retainedDimension K j
    let out := appendSpectralTail j b prep num den
    out.value.prefixSchedule = prep.value ∧
      binaryValue (W+1) out.value.terminalDimensionWord = d ∧
      out.value.tailSchedule.configuration = rationalTrainingParameters ε ∧
      binaryValue (binaryTerminalBoostScheduleWidth (W+1)) out.value.tailSchedule.counts.rounds =
        rationalTrainingRounds ε ∧
      binaryValue (binaryTerminalBoostScheduleWidth (W+1)) out.value.tailSchedule.counts.terminalSamples =
        rationalBlockSamples (rationalTerminalTolerance d ε) ∧
      binaryValue (W+1+5) out.value.tailSchedule.terminalBlocks = sweepConfidenceBlocks d ∧
      out.gates = prep.gates+j*(7*(W+1)+4*W)+binaryPrepareSpectralTailGates (W+1) := by
  let W := binarySweepScheduleWidth b
  let tail := binaryTailFromCap W j prep.value.sweepWidthWord num den
  obtain ⟨hDim,hConf,hRounds,hSamples,hBlocks,hGate⟩ :=
    binaryTailFromCap_spec W j prep.value.sweepWidthWord num den (hK.symm ▸ hPositive) hp hq
  rw [hK] at hDim hSamples hBlocks
  refine ⟨rfl,hDim,hConf,hRounds,hSamples,hBlocks,?_⟩
  change prep.gates+tail.gates = _
  rw [show tail.gates = _ from hGate]
  ring

attribute [local irreducible] binaryPrepareSpectralPrefix binaryTailFromCap binaryPrepareSpectralTail
  binaryTerminalBoostSchedule binaryCovarianceSchedule binarySweepSchedule appendSpectralTail

set_option maxHeartbeats 550000 in
set_option maxRecDepth 4096 in
theorem binaryPrepareSpectralSchedules_spec (j b : ℕ) (dim rank num den : BinaryWord b)
    (hDim : binaryValue b dim = j+1) (hp : 0 < binaryValue b num) (hq : 0 < binaryValue b den) :
    let ε := (binaryValue b num : ℚ)/(binaryValue b den : ℚ)
    let R := binaryValue b rank
    let K := rationalSweepWidth (j+1) R ε
    let d := rationalSweepTerminalDim j R ε
    let W := binarySweepScheduleWidth b
    let out := binaryPrepareSpectralSchedules j b dim rank num den
    binaryValue b out.value.prefixSchedule.inverseAccuracyWord = inverseAccuracy ε ∧
      binaryValue W out.value.prefixSchedule.sweepWidthWord = K ∧
      binaryValue (binaryCovarianceScheduleWidth W) out.value.prefixSchedule.covarianceSamplesWord =
        rationalBlockSamples (rationalCovTolerance K) ∧
      binaryValue (W+1) out.value.terminalDimensionWord = d ∧
      out.value.tailSchedule.configuration = rationalTrainingParameters ε ∧
      binaryValue (binaryTerminalBoostScheduleWidth (W+1)) out.value.tailSchedule.counts.rounds =
        rationalTrainingRounds ε ∧
      binaryValue (binaryTerminalBoostScheduleWidth (W+1)) out.value.tailSchedule.counts.terminalSamples =
        rationalBlockSamples (rationalTerminalTolerance d ε) ∧
      binaryValue (W+1+5) out.value.tailSchedule.terminalBlocks = sweepConfidenceBlocks d ∧
      out.gates = binaryPrepareSpectralSchedulesGates j b := by
  let ε := (binaryValue b num : ℚ)/(binaryValue b den : ℚ)
  let R := binaryValue b rank
  let K := rationalSweepWidth (j+1) R ε
  let W := binarySweepScheduleWidth b
  let prep := binaryPrepareSpectralPrefix b dim rank num den
  obtain ⟨hi,hK,hCov,hpg⟩ := binaryPrepareSpectralPrefix_spec b dim rank num den hp hq
  rw [hDim] at hK hCov
  have hPositive : 0 < K := by simp [K,rationalSweepWidth]
  let p : BinaryWord (W+1) := binaryWiden b num (4*b+19)
  let q : BinaryWord (W+1) := binaryWiden b den (4*b+19)
  have hP : binaryValue (W+1) p = binaryValue b num := binaryWiden_value b num (4*b+19)
  have hQ : binaryValue (W+1) q = binaryValue b den := binaryWiden_value b den (4*b+19)
  have hp' : 0 < binaryValue (W+1) p := by rw [hP]; exact hp
  have hq' : 0 < binaryValue (W+1) q := by rw [hQ]; exact hq
  have hK' : binaryValue W prep.value.sweepWidthWord = K := hK
  obtain ⟨hPrep,hTerm,hConfig,hRounds,hSamples,hBlocks,hg⟩ :=
    appendSpectralTail_spec j b prep p q hp' hq' K hK' hPositive
  rw [hP,hQ] at hConfig hRounds hSamples
  have hPrep' : (binaryPrepareSpectralSchedules j b dim rank num den).value.prefixSchedule = prep.value := hPrep
  have hGate : (binaryPrepareSpectralSchedules j b dim rank num den).gates =
      binaryPrepareSpectralSchedulesGates j b := by
    change (appendSpectralTail j b prep p q).gates = _
    rw [hg,show prep.gates = _ from hpg]
    rfl
  exact ⟨by rw [hPrep']; exact hi,by rw [hPrep']; exact hK,
    by rw [hPrep']; exact hCov,hTerm,hConfig,hRounds,hSamples,hBlocks,hGate⟩

end LeanPapers.LowRankCuts
