import LeanPapers.LowRankCuts.BinaryPrefixConfidenceSchedule

namespace LeanPapers.LowRankCuts

private def prefixConfidenceFromDimension (b : ℕ) (dim : BinaryWord b)
    (cap : BinaryWord (binarySweepScheduleWidth b)) :
    BinaryWork (BinaryWord (binaryPrefixConfidenceWidth (binarySweepScheduleWidth b)+2+5)) :=
  let W := binarySweepScheduleWidth b
  let readPrefix := binarySub b dim (binaryEncode b 1) false
  let j : BinaryWord W := binaryWiden b readPrefix.value.1 (4*b+18)
  let out := binaryPrefixConfidenceSchedule W j cap
  ⟨out.value,readPrefix.gates+out.gates⟩

attribute [local irreducible] binaryPrefixConfidenceSchedule

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem prefixConfidenceFromDimension_spec (b : ℕ) (dim : BinaryWord b)
    (cap : BinaryWord (binarySweepScheduleWidth b)) (hPos : 0 < binaryValue b dim) :
    let W := binarySweepScheduleWidth b
    let out := prefixConfidenceFromDimension b dim cap
    binaryValue (binaryPrefixConfidenceWidth W+2+5) out.value =
      realPrefixBlocks (binaryValue b dim-1) (binaryValue W cap) ∧
    out.gates = 7*b+binaryPrefixConfidenceScheduleGates W := by
  let W := binarySweepScheduleWidth b
  let readPrefix := binarySub b dim (binaryEncode b 1) false
  let j : BinaryWord W := binaryWiden b readPrefix.value.1 (4*b+18)
  have hOne : binaryValue b (binaryEncode b 1) = 1 :=
    binaryEncode_value b 1 ((Nat.succ_le_of_lt hPos).trans_lt (binaryValue_lt b dim))
  have hLe : binaryValue b (binaryEncode b 1) ≤ binaryValue b dim :=
    hOne.trans_le (Nat.succ_le_of_lt hPos)
  have hSub : binaryValue b readPrefix.value.1 = binaryValue b dim-1 := by
    change binaryValue b (binarySub b dim (binaryEncode b 1) false).value.1 = _
    rw [binarySub_value_of_le b dim (binaryEncode b 1) hLe,hOne]
  have hj : binaryValue W j = binaryValue b dim-1 :=
    (binaryWiden_value b readPrefix.value.1 (4*b+18)).trans hSub
  obtain ⟨hv,hg⟩ := binaryPrefixConfidenceSchedule_spec W j cap
  rw [hj] at hv
  exact ⟨hv,by
    change readPrefix.gates+(binaryPrefixConfidenceSchedule W j cap).gates = _
    rw [show readPrefix.gates = _ from (binarySub_spec _ _ _ _).2,hg]⟩

structure BinarySpectralSchedulesWithPrefixConfidence (b : ℕ) where
  schedule : BinarySpectralSchedules b
  prefixBlocks : BinaryWord (binaryPrefixConfidenceWidth (binarySweepScheduleWidth b)+2+5)

/-- The full prefix confidence count is prepared next to the already
verified spectral schedules, from the same dimension and retained cap. -/
def binaryPrepareSpectralSchedulesWithPrefixConfidence (j b : ℕ)
    (dim rank num den : BinaryWord b) : BinaryWork (BinarySpectralSchedulesWithPrefixConfidence b) :=
  let main := binaryPrepareSpectralSchedules j b dim rank num den
  let prefixBlocks := prefixConfidenceFromDimension b dim main.value.prefixSchedule.sweepWidthWord
  ⟨⟨main.value,prefixBlocks.value⟩,main.gates+prefixBlocks.gates⟩

attribute [local irreducible] binaryPrepareSpectralSchedules binaryPrepareSpectralPrefix
  binarySweepSchedule binaryPrepareSpectralTail

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
theorem binaryPrepareSpectralSchedulesWithPrefixConfidence_spec (j b : ℕ)
    (dim rank num den : BinaryWord b)
    (hd : binaryValue b dim = j+1) (hp : 0 < binaryValue b num) (hq : 0 < binaryValue b den) :
    let ε := (binaryValue b num:ℚ)/(binaryValue b den:ℚ)
    let K := rationalSweepWidth (j+1) (binaryValue b rank) ε
    let W := binarySweepScheduleWidth b
    let out := binaryPrepareSpectralSchedulesWithPrefixConfidence j b dim rank num den
    out.value.schedule = (binaryPrepareSpectralSchedules j b dim rank num den).value ∧
      binaryValue (binaryPrefixConfidenceWidth W+2+5) out.value.prefixBlocks = realPrefixBlocks j K ∧
      out.gates = binaryPrepareSpectralSchedulesGates j b+7*b+binaryPrefixConfidenceScheduleGates W := by
  let prep := binaryPrepareSpectralSchedules j b dim rank num den
  have hp' : 0 < binaryValue b dim := by rw [hd]; omega
  obtain ⟨_,hCap,_,_,_,_,_,_,hPG⟩ := binaryPrepareSpectralSchedules_spec j b dim rank num den hd hp hq
  obtain ⟨hB,hBG⟩ := prefixConfidenceFromDimension_spec b dim prep.value.prefixSchedule.sweepWidthWord hp'
  change binaryValue (binarySweepScheduleWidth b) prep.value.prefixSchedule.sweepWidthWord = _ at hCap
  rw [hd,Nat.add_sub_cancel,hCap] at hB
  refine ⟨rfl,hB,?_⟩
  change prep.gates+(prefixConfidenceFromDimension b dim prep.value.prefixSchedule.sweepWidthWord).gates = _
  rw [show prep.gates = _ from hPG,hBG,add_assoc]

end LeanPapers.LowRankCuts
