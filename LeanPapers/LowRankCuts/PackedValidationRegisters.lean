import LeanPapers.LowRankCuts.PackedValidationSort
import LeanPapers.LowRankCuts.BinaryBoostSelection

/-! The validation estimator retains one block of sample words and the block means. -/

namespace LeanPapers.LowRankCuts

private def sampleMeanScalar {w : ℕ} : Option (BinaryCell w) → Option (BinaryFraction w)
  | some (.scalar x) => some x
  | _ => none

private def packedValidationMean {Ω : Type*} (w : ℕ) (f : Ω → BinaryFraction w)
    (m : ℕ) (z : Samples Ω m) : SerialKernelWork (BinaryFraction w) :=
  let trace := sampleMeanTrace w f m z
  let run := serialRegisterReplay trace []
  let literals := trace.length*registerCellWidth w
  let peak := literals+run.peakRegisterBits+registerCellWidth w
  match run.tape with
  | none => ⟨⟨binaryFractionZero w,run.arithmeticGates⟩,run.readBits,run.writtenBits,peak⟩
  | some tape =>
    let load := serialReadRegister w 0 tape
    ⟨⟨(sampleMeanScalar load.value).getD (binaryFractionZero w),run.arithmeticGates⟩,
      run.readBits+load.scanned,run.writtenBits,peak⟩

def packedValidationMeanPayload (w m : ℕ) : ℕ := (4*m+7)*registerCellWidth w

private theorem packedValidationMean_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryFraction w)
    (m : ℕ) (z : Samples Ω m) :
    let out := packedValidationMean w f m z
    out.arithmetic = binaryMean w f m z ∧ out.peakRegisterBits ≤ packedValidationMeanPayload w m := by
  let trace := sampleMeanTrace w f m z
  let run := serialRegisterReplay trace []
  let old := binaryReplay trace []
  have hLen : trace.length = 2*m+3 := sampleMeanTrace_length w f m z
  obtain ⟨hT,hG,_,_,hPeak⟩ := serialRegisterReplay_spec trace []
  change run.tape = old.value.map encodeRegisterStore at hT
  change run.arithmeticGates = old.gates at hG
  change run.peakRegisterBits ≤ (0+trace.length)*registerCellWidth w at hPeak
  have hb : trace.length*registerCellWidth w+run.peakRegisterBits+registerCellWidth w ≤
      packedValidationMeanPayload w m := by
    calc
      _ ≤ trace.length*registerCellWidth w+(0+trace.length)*registerCellWidth w+registerCellWidth w :=
        Nat.add_le_add_right (Nat.add_le_add_left hPeak _) _
      _ = _ := by rw [hLen,packedValidationMeanPayload]; ring
  have hresult (cells : List (BinaryCell w)) :
      sampleMeanScalar (serialReadRegister w 0 (encodeRegisterStore cells)).value = readBinaryScalar cells 0 := by
    rw [(serialReadRegister_spec 0 cells).1]
    cases cells with
    | nil => rfl
    | cons c cs => cases c <;> rfl
  have hRun : serialRegisterReplay (sampleMeanTrace w f m z) [] = run := rfl
  cases h : old.value with
  | none =>
    have hrun : run.tape = none := by simp [hT,h]
    simp only [packedValidationMean,hRun,hrun]
    refine ⟨?_,hb⟩
    · change BinaryWork.mk (binaryFractionZero w) run.arithmeticGates =
        ⟨(old.value.bind (readBinaryScalar · 0)).getD (binaryFractionZero w),old.gates⟩
      simp [h,hG]
  | some cells =>
    have hrun : run.tape = some (encodeRegisterStore cells) := by simp [hT,h]
    simp only [packedValidationMean,hRun,hrun]
    refine ⟨?_,hb⟩
    · change BinaryWork.mk ((sampleMeanScalar (serialReadRegister w 0 (encodeRegisterStore cells)).value).getD
        (binaryFractionZero w)) run.arithmeticGates =
        ⟨(old.value.bind (readBinaryScalar · 0)).getD (binaryFractionZero w),old.gates⟩
      simp only [hresult,hG,h,Option.bind_some]

def packedValidationBlocks {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w)) (m : ℕ) :
    (b : ℕ) → Samples (Samples Ω m) b → SerialKernelWork (List (BinaryFraction w))
  | 0, _ => ⟨⟨[],0⟩,0,0,0⟩
  | b+1, z =>
    let data := mapSamples f m z.1
    let head := packedValidationMean w BinaryWork.value m data
    let tail := packedValidationBlocks w f m b z.2
    ⟨⟨head.arithmetic.value :: tail.arithmetic.value,
        sampledGateCount id m data+head.arithmetic.gates+tail.arithmetic.gates⟩,
      head.readBits+tail.readBits,head.writtenBits+tail.writtenBits,
      max (m*registerCellWidth w+head.peakRegisterBits) (registerCellWidth w+tail.peakRegisterBits)⟩

theorem packedValidationBlocks_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (z : Samples (Samples Ω m) b) :
    let out := packedValidationBlocks w f m b z
    let tape := mapSamples (mapSamples f m) b z
    let blocks := sampleValues (binaryMean w BinaryWork.value m) b tape
    out.arithmetic.value = blocks.map BinaryWork.value ∧
      out.arithmetic.gates = (sampleValues (sampledGateCount id m) b tape).sum+(blocks.map BinaryWork.gates).sum ∧
      out.peakRegisterBits ≤ (m+b)*registerCellWidth w+packedValidationMeanPayload w m := by
  induction b with
  | zero => simp [packedValidationBlocks,sampleValues]
  | succ b ih =>
    let data := mapSamples f m z.1
    let tail := packedValidationBlocks w f m b z.2
    obtain ⟨hv,hg,hp⟩ := ih z.2
    obtain ⟨hm,hmp⟩ := packedValidationMean_spec w BinaryWork.value m data
    simp only [packedValidationBlocks,mapSamples,sampleValues,List.map_cons,List.sum_cons]
    refine ⟨?_,?_,?_⟩
    · rw [hm,hv]
    · rw [hm,hg]
      ring
    · apply max_le
      · exact (Nat.add_le_add_left hmp _).trans (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
      · change registerCellWidth w+tail.peakRegisterBits ≤ _
        exact (Nat.add_le_add_left hp _).trans_eq (by ring)

def packedValidationEstimatePayload (w m b : ℕ) : ℕ :=
  max ((m+b)*registerCellWidth w+packedValidationMeanPayload w m)
    ((4*b^2+3)*registerCellWidth w)

/-- The validation tape is input. Process its blocks in order, retain their
means, then use the same median merge order as the binary reference. -/
def packedSerialValidationEstimate {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (tape : Samples (Samples Ω m) b) : SerialKernelWork (BinaryFraction w) :=
  let values := packedValidationBlocks w f m b tape
  let middle := packedValidationMedian values.arithmetic.value
  ⟨⟨middle.arithmetic.value,values.arithmetic.gates+middle.arithmetic.gates⟩,
    values.readBits+middle.readBits,values.writtenBits+middle.writtenBits,
    max values.peakRegisterBits middle.peakRegisterBits⟩

/-- The serial estimator preserves the exact score and arithmetic gate
count. The workspace counts its block words, register tape and median
lists. Its input draw tape and scalar sample evaluator are supplied. -/
theorem packedSerialValidationEstimate_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (z : Samples (Samples Ω m) b) :
    let out := packedSerialValidationEstimate w f m b z
    out.arithmetic = binaryMedianOfSampledWork w f m b z ∧
      out.peakRegisterBits ≤ packedValidationEstimatePayload w m b := by
  let values := packedValidationBlocks w f m b z
  obtain ⟨hv,hg,hp⟩ := packedValidationBlocks_spec w f m b z
  obtain ⟨hm,hmp⟩ := packedValidationMedian_spec values.arithmetic.value
  have hlen : values.arithmetic.value.length = b := by
    rw [show values.arithmetic.value = _ from hv,List.length_map,sampleValues_length]
  rw [hlen] at hmp
  refine ⟨?_,max_le_max hp hmp⟩
  change (packedValidationMedian (packedValidationBlocks w f m b z).arithmetic.value).arithmetic =
    binaryMedian (packedValidationBlocks w f m b z).arithmetic.value at hm
  rw [hv] at hm
  simp only [packedSerialValidationEstimate,binaryMedianOfSampledWork,binaryMedianOfMeans,hm,hv,hg,add_assoc]

def packedSerialBoostTest {Ω : Type*} {w : ℕ} (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (move : BinaryScoreMove Ω w) : SerialKernelWork Bool :=
  let val := packedSerialValidationEstimate w (binaryValidationSample η program f move) cfg.blockSize cfg.blocks pool
  let test := binaryFractionLt val.arithmetic.value threshold
  ⟨⟨!test.value,val.arithmetic.gates+test.gates+1⟩,val.readBits,val.writtenBits,
    val.peakRegisterBits+2*registerCellWidth w⟩

theorem packedSerialBoostTest_spec {Ω : Type*} {w : ℕ} (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (move : BinaryScoreMove Ω w) :
    let out := packedSerialBoostTest cfg η threshold program f pool move
    out.arithmetic = binaryBoostTest cfg η threshold program f pool move ∧
      out.peakRegisterBits ≤ packedValidationEstimatePayload w cfg.blockSize cfg.blocks+2*registerCellWidth w := by
  obtain ⟨hv,hp⟩ := packedSerialValidationEstimate_spec w (binaryValidationSample η program f move)
    cfg.blockSize cfg.blocks pool
  exact ⟨by simp only [packedSerialBoostTest,binaryBoostTest,binaryBoostEstimate,hv],Nat.add_le_add_right hp _⟩

end LeanPapers.LowRankCuts
