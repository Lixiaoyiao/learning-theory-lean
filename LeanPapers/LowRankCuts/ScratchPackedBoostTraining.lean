import LeanPapers.LowRankCuts.ScratchPackedBoostSample
import LeanPapers.LowRankCuts.SerialPackedValidationFullScratch

/-! Stream the packed booster using the actual scratch-aware residual and validation sample. -/

namespace LeanPapers.LowRankCuts

def scratchSamplePackedBoostTest {n w : ℕ} (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (program : List (PackedBoostMove n w))
    (f : Cube (Fin (n+1)) → BinaryFraction w)
    (tape : Samples (Samples (Cube (Fin (n+1))) cfg.blockSize) cfg.blocks)
    (move : PackedBoostMove n w) : SerialKernelWork Bool :=
  let sample x := (scratchPackedValidationSample order η program f move x).arithmetic
  let e := packedFullScratchEstimate w sample cfg.blockSize cfg.blocks tape
  let cmp := serialFractionLt e.arithmetic.value threshold
  ⟨⟨!cmp.arithmetic.value,e.arithmetic.gates+cmp.arithmetic.gates+1⟩,e.readBits,e.writtenBits,
    max (e.peakRegisterBits+2*registerCellWidth w) (cmp.peakBits+2*registerCellWidth w)⟩

theorem scratchSamplePackedBoostTest_exact {n w : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (η threshold : BinaryFraction w) (program : List (PackedBoostMove n w))
    (f : Cube (Fin (n+1)) → BinaryFraction w)
    (tape : Samples (Samples (Cube (Fin (n+1))) cfg.blockSize) cfg.blocks) (move : PackedBoostMove n w) :
    (scratchSamplePackedBoostTest order cfg η threshold program f tape move).arithmetic =
      binaryBoostTest cfg η threshold (program.map (PackedBoostMove.toChargedBinary order)) f tape
        (move.toChargedBinary order) := by
  have h : (fun x => (scratchPackedValidationSample order η program f move x).arithmetic) =
      binaryValidationSample η (program.map (PackedBoostMove.toChargedBinary order)) f
        (move.toChargedBinary order) := funext (scratchPackedValidationSample_exact order η program f move)
  simp only [scratchSamplePackedBoostTest,h]
  exact (packedFullScratchBoostTest_spec cfg η threshold
    (program.map (PackedBoostMove.toChargedBinary order)) f tape (move.toChargedBinary order)).1

/-- A reusable region for sample arithmetic. The same region can be used for
residuals during weak training and for validation samples. -/
def scratchPackedEvaluatorBuffer (n K w : ℕ) : ℕ :=
  max (scratchPackedBoostResidualPeak n K w) (scratchPackedValidationSamplePeak n K w)

def scratchSamplePackedValidationBuffer (n K w : ℕ) (cfg : RationalBoostParameters) : ℕ :=
  packedFullScratchValidationBuffer w cfg+scratchPackedEvaluatorBuffer n K w+
    scratchCheckedOperationPeak w

theorem scratchSamplePackedBoostTest_workspace {n w K : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (η threshold : BinaryFraction w) (program : List (PackedBoostMove n w))
    (f : Cube (Fin (n+1)) → BinaryFraction w)
    (tape : Samples (Samples (Cube (Fin (n+1))) cfg.blockSize) cfg.blocks) (move : PackedBoostMove n w)
    (h : ∀ m ∈ program, m.Within order K) (hm : move.Within order K) :
    (scratchSamplePackedBoostTest order cfg η threshold program f tape move).peakRegisterBits ≤
        packedFullScratchValidationBuffer w cfg ∧
      ∀ x, (scratchPackedValidationSample order η program f move x).peakBits ≤ scratchPackedEvaluatorBuffer n K w := by
  have he : (fun x => (scratchPackedValidationSample order η program f move x).arithmetic) =
      binaryValidationSample η (program.map (PackedBoostMove.toChargedBinary order)) f
        (move.toChargedBinary order) := funext (scratchPackedValidationSample_exact order η program f move)
  constructor
  · simp only [scratchSamplePackedBoostTest,he]
    exact (packedFullScratchBoostTest_spec cfg η threshold
      (program.map (PackedBoostMove.toChargedBinary order)) f tape (move.toChargedBinary order)).2
  · intro x
    exact (scratchPackedValidationSample_spec order η program f move x h hm).2.trans (le_max_right _ _)

private def scratchSamplePackedBoostSelect {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) : PackedModelWork (Option (PackedBoostMove n w)) :=
  let residual := fun x => (scratchPackedBoostResidual order η s.program f x).arithmetic
  let threshold := scratchCheckedOperation .add η η
  let test := fun m => (scratchSamplePackedBoostTest order cfg η threshold.arithmetic.value s.program f d.2 m).arithmetic
  let sign := test .correctSign
  if sign.value then ⟨⟨some .correctSign,threshold.arithmetic.gates+sign.gates⟩,2⟩
  else
    let make (seed : Seed) := let r := weak residual seed
      BinaryWork.mk (packedWeakCandidate r.value) r.gates
    let next := streamCandidates make test cfg.weakCalls d.1
    ⟨⟨next.arithmetic.value,threshold.arithmetic.gates+sign.gates+next.arithmetic.gates⟩,max 2 next.peakModelBits⟩

private theorem scratchSamplePackedBoostSelect_exact {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) :
    scratchSamplePackedBoostSelect order cfg weak η f s d =
      streamingPackedBoostSelectWith order cfg (binaryBoostTest cfg) weak η f s d := by
  let θ := (binaryCheckedOperation .add η η).value
  have hR : (fun x => (scratchPackedBoostResidual order η s.program f x).arithmetic) =
      binaryBoostResidual η (s.program.map (PackedBoostMove.toChargedBinary order)) f :=
    funext (scratchPackedBoostResidual_exact order η s.program f)
  have hV : (fun m => (scratchSamplePackedBoostTest order cfg η θ s.program f d.2 m).arithmetic) =
      binaryBoostTest cfg η θ (s.program.map (PackedBoostMove.toChargedBinary order)) f d.2 ∘
        PackedBoostMove.toChargedBinary order :=
    funext (scratchSamplePackedBoostTest_exact order cfg η θ s.program f d.2)
  have hSign : (scratchSamplePackedBoostTest order cfg η θ s.program f d.2 .correctSign).arithmetic =
      (binaryBoostTest cfg η θ (s.program.map (PackedBoostMove.toChargedBinary order)) f d.2 ∘
        PackedBoostMove.toChargedBinary order) .correctSign := congrFun hV _
  simp only [scratchSamplePackedBoostSelect,(scratchCheckedOperation_spec .add η η).1,hR,
    show (binaryCheckedOperation .add η η).value = θ from rfl,hV,hSign,streamingPackedBoostSelectWith]

private def scratchSamplePackedBoostStep {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) : PackedModelWork (PackedBoostState n w) :=
  let kept := packedBoostPayloadBits s.program
  if s.stopped then ⟨⟨s,0⟩,kept⟩
  else
    let sel := scratchSamplePackedBoostSelect order cfg weak η f s d
    let out := match sel.arithmetic.value with
      | none => ⟨s.program,true⟩
      | some m => ⟨m :: s.program,false⟩
    ⟨⟨out,sel.arithmetic.gates⟩,kept+sel.peakModelBits⟩

private theorem scratchSamplePackedBoostStep_exact {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) :
    scratchSamplePackedBoostStep order cfg weak η f s d = streamingPackedBoostStep order cfg weak η f s d := by
  simp only [scratchSamplePackedBoostStep,scratchSamplePackedBoostSelect_exact,streamingPackedBoostStep,
    streamingPackedBoostStepWith]
  rfl

private def scratchSamplePackedRunCore {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) : (rounds : ℕ) → PackedBoostState n w →
      Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds → PackedModelWork (PackedBoostState n w)
  | 0,s,_ => ⟨⟨s,0⟩,packedBoostPayloadBits s.program⟩
  | k+1,s,d =>
    let head := scratchSamplePackedBoostStep order cfg weak η f s d.1
    let tail := scratchSamplePackedRunCore order cfg weak η f k head.arithmetic.value d.2
    ⟨⟨tail.arithmetic.value,head.arithmetic.gates+tail.arithmetic.gates⟩,
      max head.peakModelBits tail.peakModelBits⟩

theorem scratchSamplePackedRunCore_exact {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds) :
    scratchSamplePackedRunCore order cfg weak η f rounds s draws = streamingPackedBoostRun order cfg weak η f rounds s draws := by
  induction rounds generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [scratchSamplePackedRunCore,scratchSamplePackedBoostStep_exact,ih]
    rfl

def scratchSampleStreamingPackedBoostRun {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds K : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds) :
    SerialPackedBoostWorkspace (PackedBoostState n w) :=
  let out := scratchSamplePackedRunCore order cfg weak η f rounds s draws
  ⟨out.arithmetic,out.peakModelBits,scratchSamplePackedValidationBuffer n K w cfg⟩

/-- The scratch-backed sampled evaluator is used by both the training
residual callback and validation. Draws and weak training itself are supplied. -/
theorem scratchSampleStreamingPackedBoostRun_spec {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K)
    (hProg : ∀ move ∈ s.program, move.Within order K) :
    let out := scratchSampleStreamingPackedBoostRun order cfg weak η f rounds K s draws
    let eager := packedBoostRun order cfg weak η f rounds s draws
    out.arithmetic.value = eager.value ∧ out.arithmetic.gates ≤ eager.gates ∧
      out.peakModelBits+out.validationBufferBits ≤
        (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w)+scratchSamplePackedValidationBuffer n K w cfg := by
  obtain ⟨hv,hg,hp⟩ := streamingPackedBoostRun_spec order cfg weak η f rounds s draws hFit hProg
  simp only [scratchSampleStreamingPackedBoostRun,scratchSamplePackedRunCore_exact]
  exact ⟨hv,hg,Nat.add_le_add_right hp _⟩

end LeanPapers.LowRankCuts
