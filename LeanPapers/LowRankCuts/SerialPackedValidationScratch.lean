import LeanPapers.LowRankCuts.SerialBinaryArithmeticScratch
import LeanPapers.LowRankCuts.SerialPackedBoostWorkspace

/-! Use the serial fraction comparison tapes in the actual validation loop. -/

namespace LeanPapers.LowRankCuts

/-- Run the same merge schedule with the Boolean scratch comparator, reserving
one comparator arena throughout the sort. -/
def packedScratchValidationMedian {w : ℕ} (xs : List (BinaryFraction w)) :
    SerialKernelWork (BinaryFraction w) :=
  let sorted := sortWithSlots (fun a b => !(serialFractionLt b a).arithmetic.value) xs
  ⟨⟨sorted.arithmetic.value.getD (xs.length/2) (binaryFractionZero w),
    sorted.arithmetic.steps*(binaryComparisonGateBound w+1)⟩,0,0,
    (sorted.peakSlots+1)*registerCellWidth w+serialFractionComparisonPeakBits w⟩

theorem packedScratchValidationMedian_spec {w : ℕ} (xs : List (BinaryFraction w)) :
    let out := packedScratchValidationMedian xs
    out.arithmetic = binaryMedian xs ∧
      out.peakRegisterBits ≤ (4*xs.length^2+3)*registerCellWidth w+serialFractionComparisonPeakBits w := by
  have hcmp : (fun a b : BinaryFraction w => !(serialFractionLt b a).arithmetic.value) =
      (fun a b : BinaryFraction w => !(binaryFractionLt b a).value) := by
    funext a b
    rw [(serialFractionLt_spec b a).1]
  obtain ⟨hv,hp⟩ := packedValidationMedian_spec xs
  unfold packedScratchValidationMedian
  simp only [hcmp]
  exact ⟨hv,Nat.add_le_add_right hp _⟩

def packedScratchValidationEstimate {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (tape : Samples (Samples Ω m) b) : SerialKernelWork (BinaryFraction w) :=
  let values := packedValidationBlocks w f m b tape
  let middle := packedScratchValidationMedian values.arithmetic.value
  ⟨⟨middle.arithmetic.value,values.arithmetic.gates+middle.arithmetic.gates⟩,
    values.readBits+middle.readBits,values.writtenBits+middle.writtenBits,
    max values.peakRegisterBits middle.peakRegisterBits⟩

theorem packedScratchValidationEstimate_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (tape : Samples (Samples Ω m) b) :
    let out := packedScratchValidationEstimate w f m b tape
    out.arithmetic = binaryMedianOfSampledWork w f m b tape ∧
      out.peakRegisterBits ≤ packedValidationEstimatePayload w m b+serialFractionComparisonPeakBits w := by
  let values := packedValidationBlocks w f m b tape
  obtain ⟨hm,hp⟩ := packedScratchValidationMedian_spec values.arithmetic.value
  obtain ⟨hm₀,_⟩ := packedValidationMedian_spec values.arithmetic.value
  obtain ⟨hv,_,hvp⟩ := packedValidationBlocks_spec w f m b tape
  obtain ⟨he,_⟩ := packedSerialValidationEstimate_spec w f m b tape
  have hl : values.arithmetic.value.length = b := by
    rw [show values.arithmetic.value = _ from hv,List.length_map,sampleValues_length]
  have hm' : (packedScratchValidationMedian values.arithmetic.value).arithmetic =
    (packedValidationMedian values.arithmetic.value).arithmetic := hm.trans hm₀.symm
  refine ⟨?_,?_⟩
  · change BinaryWork.mk (packedScratchValidationMedian values.arithmetic.value).arithmetic.value
      (values.arithmetic.gates+(packedScratchValidationMedian values.arithmetic.value).arithmetic.gates) = _
    rw [hm']
    exact he
  · change max values.peakRegisterBits (packedScratchValidationMedian values.arithmetic.value).peakRegisterBits ≤ _
    have hb : (m+b)*registerCellWidth w+packedValidationMeanPayload w m ≤ packedValidationEstimatePayload w m b :=
      le_max_left _ _
    have hs : (4*b^2+3)*registerCellWidth w ≤ packedValidationEstimatePayload w m b := le_max_right _ _
    rw [hl] at hp
    exact max_le (hvp.trans (hb.trans (Nat.le_add_right _ _))) (hp.trans (Nat.add_le_add_right hs _))

def packedScratchBoostValidationBuffer (w : ℕ) (cfg : RationalBoostParameters) : ℕ :=
  packedBoostValidationBuffer w cfg+serialFractionComparisonPeakBits w

/-- Execute both types of validation comparison with serial scratch tapes. -/
def packedScratchBoostTest {Ω : Type*} {w : ℕ} (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (tape : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (move : BinaryScoreMove Ω w) : SerialKernelWork Bool :=
  let e := packedScratchValidationEstimate w (binaryValidationSample η program f move) cfg.blockSize cfg.blocks tape
  let cmp := serialFractionLt e.arithmetic.value threshold
  ⟨⟨!cmp.arithmetic.value,e.arithmetic.gates+cmp.arithmetic.gates+1⟩,e.readBits,e.writtenBits,
    max (e.peakRegisterBits+2*registerCellWidth w) (cmp.peakBits+2*registerCellWidth w)⟩

theorem packedScratchBoostTest_spec {Ω : Type*} {w : ℕ} (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (tape : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (move : BinaryScoreMove Ω w) :
    let out := packedScratchBoostTest cfg η threshold program f tape move
    out.arithmetic = binaryBoostTest cfg η threshold program f tape move ∧
      out.peakRegisterBits ≤ packedScratchBoostValidationBuffer w cfg := by
  let e := packedScratchValidationEstimate w (binaryValidationSample η program f move) cfg.blockSize cfg.blocks tape
  let cmp := serialFractionLt e.arithmetic.value threshold
  obtain ⟨he,hp⟩ := packedScratchValidationEstimate_spec w (binaryValidationSample η program f move)
    cfg.blockSize cfg.blocks tape
  obtain ⟨hc,hcp⟩ := serialFractionLt_spec e.arithmetic.value threshold
  change e.arithmetic = _ at he
  change cmp.arithmetic = _ at hc
  change e.peakRegisterBits ≤ _ at hp
  change cmp.peakBits ≤ _ at hcp
  refine ⟨?_,?_⟩
  · change BinaryWork.mk (!cmp.arithmetic.value) (e.arithmetic.gates+cmp.arithmetic.gates+1) = _
    rw [hc,he,binaryBoostTest,binaryBoostEstimate]
  · change max (e.peakRegisterBits+2*registerCellWidth w) (cmp.peakBits+2*registerCellWidth w) ≤ _
    unfold packedScratchBoostValidationBuffer packedBoostValidationBuffer
    exact max_le (by omega) (by omega)

private def scratchPackedBoostValidator {n w : ℕ} (cfg : RationalBoostParameters) :
    PackedBoostValidator n w cfg := fun η threshold program f tape move =>
  (packedScratchBoostTest cfg η threshold program f tape move).arithmetic

private theorem scratchPackedBoostValidator_eq {n w : ℕ} (cfg : RationalBoostParameters) :
    scratchPackedBoostValidator (n := n) (w := w) cfg = binaryBoostTest cfg := by
  funext η threshold program f tape move
  exact (packedScratchBoostTest_spec cfg η threshold program f tape move).1

def scratchStreamingPackedBoostRun {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds) :
    SerialPackedBoostWorkspace (PackedBoostState n w) :=
  let out := streamingPackedBoostRunWith order cfg (scratchPackedBoostValidator cfg) weak η f rounds s draws
  ⟨out.arithmetic,out.peakModelBits,packedScratchBoostValidationBuffer w cfg⟩

/-- Model records and the reusable validator buffer, including comparator
scratch. The scalar evaluator and mean normalization supply their own
inner arithmetic workspaces. -/
theorem scratchStreamingPackedBoostRun_spec {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K)
    (hProg : ∀ move ∈ s.program, move.Within order K) :
    let out := scratchStreamingPackedBoostRun order cfg weak η f rounds s draws
    let eager := packedBoostRun order cfg weak η f rounds s draws
    out.arithmetic.value = eager.value ∧ out.arithmetic.gates ≤ eager.gates ∧
      out.peakModelBits+out.validationBufferBits ≤
        (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w)+packedScratchBoostValidationBuffer w cfg := by
  obtain ⟨hv,hg,hp⟩ := streamingPackedBoostRun_spec order cfg weak η f rounds s draws hFit hProg
  simp only [scratchStreamingPackedBoostRun,scratchPackedBoostValidator_eq]
  exact ⟨hv,hg,Nat.add_le_add_right hp _⟩

end LeanPapers.LowRankCuts
