import LeanPapers.LowRankCuts.SerialPackedValidationScratch
import LeanPapers.LowRankCuts.SerialScratchRegisterReplay

/-! Use checked scalar scratch during the validation block means as well as the comparisons. -/

namespace LeanPapers.LowRankCuts

private def meanScalarFromCell {w : ℕ} : Option (BinaryCell w) → Option (BinaryFraction w)
  | some (.scalar x) => some x
  | _ => none

private def packedFullScratchMean {Ω : Type*} (w : ℕ) (f : Ω → BinaryFraction w)
    (m : ℕ) (z : Samples Ω m) : SerialKernelWork (BinaryFraction w) :=
  let trace := sampleMeanTrace w f m z
  let run := serialScratchRegisterReplay trace []
  let peak := trace.length*registerCellWidth w+run.peakRegisterBits+registerCellWidth w
  match run.tape with
  | none => ⟨⟨binaryFractionZero w,run.arithmeticGates⟩,run.readBits,run.writtenBits,peak⟩
  | some tape =>
    let load := serialReadRegister w 0 tape
    ⟨⟨(meanScalarFromCell load.value).getD (binaryFractionZero w),run.arithmeticGates⟩,
      run.readBits+load.scanned,run.writtenBits,peak⟩

private theorem packedFullScratchMean_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryFraction w)
    (m : ℕ) (z : Samples Ω m) :
    let out := packedFullScratchMean w f m z
    out.arithmetic = binaryMean w f m z ∧
      out.peakRegisterBits ≤ packedValidationMeanPayload w m+serialRegisterScratchArena w := by
  let trace := sampleMeanTrace w f m z
  let run := serialScratchRegisterReplay trace []
  let old := binaryReplay trace []
  have hLen : trace.length = 2*m+3 := sampleMeanTrace_length w f m z
  obtain ⟨ht,hg,hp⟩ := serialScratchSampleMeanTrace_spec w f m z
  change run.tape = old.value.map encodeRegisterStore at ht
  change run.arithmeticGates = old.gates at hg
  change run.peakRegisterBits ≤ _ at hp
  have hB : trace.length*registerCellWidth w+run.peakRegisterBits+registerCellWidth w ≤
      packedValidationMeanPayload w m+serialRegisterScratchArena w := by
    rw [hLen,packedValidationMeanPayload]
    exact (Nat.add_le_add_right (Nat.add_le_add_left hp _) _).trans_eq (by ring)
  have hscalar (cells : List (BinaryCell w)) :
      meanScalarFromCell (serialReadRegister w 0 (encodeRegisterStore cells)).value = readBinaryScalar cells 0 := by
    rw [(serialReadRegister_spec 0 cells).1]
    cases cells with
    | nil => rfl
    | cons c cs => cases c <;> rfl
  have hRun : serialScratchRegisterReplay (sampleMeanTrace w f m z) [] = run := rfl
  cases h : old.value with
  | none =>
    have hrun : run.tape = none := by simp [ht,h]
    simp only [packedFullScratchMean,hRun,hrun]
    refine ⟨?_,hB⟩
    change BinaryWork.mk (binaryFractionZero w) run.arithmeticGates =
      ⟨(old.value.bind (readBinaryScalar · 0)).getD (binaryFractionZero w),old.gates⟩
    simp [h,hg]
  | some cells =>
    have hrun : run.tape = some (encodeRegisterStore cells) := by simp [ht,h]
    simp only [packedFullScratchMean,hRun,hrun]
    refine ⟨?_,hB⟩
    change BinaryWork.mk ((meanScalarFromCell (serialReadRegister w 0 (encodeRegisterStore cells)).value).getD
      (binaryFractionZero w)) run.arithmeticGates =
      ⟨(old.value.bind (readBinaryScalar · 0)).getD (binaryFractionZero w),old.gates⟩
    simp only [hscalar,hg,h,Option.bind_some]

private def packedFullScratchBlocks {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w)) (m : ℕ) :
    (b : ℕ) → Samples (Samples Ω m) b → SerialKernelWork (List (BinaryFraction w))
  | 0,_ => ⟨⟨[],0⟩,0,0,0⟩
  | b+1,z =>
    let data := mapSamples f m z.1
    let head := packedFullScratchMean w BinaryWork.value m data
    let tail := packedFullScratchBlocks w f m b z.2
    ⟨⟨head.arithmetic.value :: tail.arithmetic.value,
        sampledGateCount id m data+head.arithmetic.gates+tail.arithmetic.gates⟩,
      head.readBits+tail.readBits,head.writtenBits+tail.writtenBits,
      max (m*registerCellWidth w+head.peakRegisterBits) (registerCellWidth w+tail.peakRegisterBits)⟩

private theorem packedFullScratchBlocks_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (z : Samples (Samples Ω m) b) :
    let out := packedFullScratchBlocks w f m b z
    let tape := mapSamples (mapSamples f m) b z
    let blocks := sampleValues (binaryMean w BinaryWork.value m) b tape
    out.arithmetic.value = blocks.map BinaryWork.value ∧
      out.arithmetic.gates = (sampleValues (sampledGateCount id m) b tape).sum+(blocks.map BinaryWork.gates).sum ∧
      out.peakRegisterBits ≤ (m+b)*registerCellWidth w+packedValidationMeanPayload w m+serialRegisterScratchArena w := by
  induction b with
  | zero => simp [packedFullScratchBlocks,sampleValues]
  | succ b ih =>
    let data := mapSamples f m z.1
    let tail := packedFullScratchBlocks w f m b z.2
    obtain ⟨hv,hg,hp⟩ := ih z.2
    obtain ⟨hm,hmp⟩ := packedFullScratchMean_spec w BinaryWork.value m data
    simp only [packedFullScratchBlocks,mapSamples,sampleValues,List.map_cons,List.sum_cons]
    refine ⟨?_,?_,?_⟩
    · rw [hm,hv]
    · rw [hm,hg]
      ring
    · apply max_le
      · refine (Nat.add_le_add_left hmp _).trans ?_
        have hm : m*registerCellWidth w ≤ (m+(b+1))*registerCellWidth w :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        omega
      · change registerCellWidth w+tail.peakRegisterBits ≤ _
        exact (Nat.add_le_add_left hp _).trans_eq (by ring)

def packedFullScratchEstimate {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (tape : Samples (Samples Ω m) b) : SerialKernelWork (BinaryFraction w) :=
  let values := packedFullScratchBlocks w f m b tape
  let middle := packedScratchValidationMedian values.arithmetic.value
  ⟨⟨middle.arithmetic.value,values.arithmetic.gates+middle.arithmetic.gates⟩,
    values.readBits+middle.readBits,values.writtenBits+middle.writtenBits,
    max values.peakRegisterBits middle.peakRegisterBits⟩

theorem packedFullScratchEstimate_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (tape : Samples (Samples Ω m) b) :
    let out := packedFullScratchEstimate w f m b tape
    out.arithmetic = binaryMedianOfSampledWork w f m b tape ∧
      out.peakRegisterBits ≤ packedValidationEstimatePayload w m b+serialFractionComparisonPeakBits w+
        serialRegisterScratchArena w := by
  let values := packedFullScratchBlocks w f m b tape
  obtain ⟨hm,hmp⟩ := packedScratchValidationMedian_spec values.arithmetic.value
  obtain ⟨hv,hg,hp⟩ := packedFullScratchBlocks_spec w f m b tape
  obtain ⟨hv₀,hg₀,_⟩ := packedValidationBlocks_spec w f m b tape
  obtain ⟨he,_⟩ := packedScratchValidationEstimate_spec w f m b tape
  have hv' : values.arithmetic.value = (packedValidationBlocks w f m b tape).arithmetic.value := hv.trans hv₀.symm
  have hg' : values.arithmetic.gates = (packedValidationBlocks w f m b tape).arithmetic.gates := hg.trans hg₀.symm
  have hl : values.arithmetic.value.length = b := by
    rw [show values.arithmetic.value = _ from hv,List.length_map,sampleValues_length]
  rw [hl] at hmp
  refine ⟨?_,?_⟩
  · change BinaryWork.mk (packedScratchValidationMedian values.arithmetic.value).arithmetic.value
      (values.arithmetic.gates+(packedScratchValidationMedian values.arithmetic.value).arithmetic.gates) = _
    rw [hv',hg']
    exact he
  · change max values.peakRegisterBits (packedScratchValidationMedian values.arithmetic.value).peakRegisterBits ≤ _
    change values.peakRegisterBits ≤ _ at hp
    have hb : (m+b)*registerCellWidth w+packedValidationMeanPayload w m ≤ packedValidationEstimatePayload w m b :=
      le_max_left _ _
    have hs : (4*b^2+3)*registerCellWidth w ≤ packedValidationEstimatePayload w m b := le_max_right _ _
    exact max_le (by omega) (by omega)

def packedFullScratchValidationBuffer (w : ℕ) (cfg : RationalBoostParameters) : ℕ :=
  packedScratchBoostValidationBuffer w cfg+serialRegisterScratchArena w

def packedFullScratchBoostTest {Ω : Type*} {w : ℕ} (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (tape : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (move : BinaryScoreMove Ω w) : SerialKernelWork Bool :=
  let e := packedFullScratchEstimate w (binaryValidationSample η program f move) cfg.blockSize cfg.blocks tape
  let cmp := serialFractionLt e.arithmetic.value threshold
  ⟨⟨!cmp.arithmetic.value,e.arithmetic.gates+cmp.arithmetic.gates+1⟩,e.readBits,e.writtenBits,
    max (e.peakRegisterBits+2*registerCellWidth w) (cmp.peakBits+2*registerCellWidth w)⟩

theorem packedFullScratchBoostTest_spec {Ω : Type*} {w : ℕ} (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (tape : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (move : BinaryScoreMove Ω w) :
    let out := packedFullScratchBoostTest cfg η threshold program f tape move
    out.arithmetic = binaryBoostTest cfg η threshold program f tape move ∧
      out.peakRegisterBits ≤ packedFullScratchValidationBuffer w cfg := by
  let e := packedFullScratchEstimate w (binaryValidationSample η program f move) cfg.blockSize cfg.blocks tape
  let cmp := serialFractionLt e.arithmetic.value threshold
  obtain ⟨he,hp⟩ := packedFullScratchEstimate_spec w (binaryValidationSample η program f move)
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
    unfold packedFullScratchValidationBuffer packedScratchBoostValidationBuffer packedBoostValidationBuffer
    exact max_le (by omega) (by omega)

private def fullScratchPackedValidator {n w : ℕ} (cfg : RationalBoostParameters) :
    PackedBoostValidator n w cfg := fun η threshold program f tape move =>
  (packedFullScratchBoostTest cfg η threshold program f tape move).arithmetic

private theorem fullScratchPackedValidator_eq {n w : ℕ} (cfg : RationalBoostParameters) :
    fullScratchPackedValidator (n := n) (w := w) cfg = binaryBoostTest cfg := by
  funext η threshold program f tape move
  exact (packedFullScratchBoostTest_spec cfg η threshold program f tape move).1

def fullScratchStreamingPackedBoostRun {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds) :
    SerialPackedBoostWorkspace (PackedBoostState n w) :=
  let out := streamingPackedBoostRunWith order cfg (fullScratchPackedValidator cfg) weak η f rounds s draws
  ⟨out.arithmetic,out.peakModelBits,packedFullScratchValidationBuffer w cfg⟩

/-- The streamed booster with serial comparator and block-mean normalization
scratch. The input tapes, weak learner and sample evaluator are supplied kernels. -/
theorem fullScratchStreamingPackedBoostRun_spec {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K)
    (hProg : ∀ move ∈ s.program, move.Within order K) :
    let out := fullScratchStreamingPackedBoostRun order cfg weak η f rounds s draws
    let eager := packedBoostRun order cfg weak η f rounds s draws
    out.arithmetic.value = eager.value ∧ out.arithmetic.gates ≤ eager.gates ∧
      out.peakModelBits+out.validationBufferBits ≤
        (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w)+packedFullScratchValidationBuffer w cfg := by
  obtain ⟨hv,hg,hp⟩ := streamingPackedBoostRun_spec order cfg weak η f rounds s draws hFit hProg
  simp only [fullScratchStreamingPackedBoostRun,fullScratchPackedValidator_eq]
  exact ⟨hv,hg,Nat.add_le_add_right hp _⟩

end LeanPapers.LowRankCuts
