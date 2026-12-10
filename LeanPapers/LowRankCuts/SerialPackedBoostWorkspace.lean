import LeanPapers.LowRankCuts.StreamingPackedBoostTraining
import LeanPapers.LowRankCuts.PackedValidationRegisters

/-! Run the streaming packed booster with the serial block validator. -/

namespace LeanPapers.LowRankCuts

private def serialPackedBoostValidator {n w : ℕ} (cfg : RationalBoostParameters) :
    PackedBoostValidator n w cfg := fun η threshold program f tape move =>
  (packedSerialBoostTest cfg η threshold program f tape move).arithmetic

private theorem serialPackedBoostValidator_eq {n w : ℕ} (cfg : RationalBoostParameters) :
    serialPackedBoostValidator (n := n) (w := w) cfg = binaryBoostTest cfg := by
  funext η threshold program f tape move
  exact (packedSerialBoostTest_spec cfg η threshold program f tape move).1

def packedBoostValidationBuffer (w : ℕ) (cfg : RationalBoostParameters) : ℕ :=
  packedValidationEstimatePayload w cfg.blockSize cfg.blocks+2*registerCellWidth w

/-- One buffer is shared by all validations. The model payload and this
buffer can coexist. Their bound concerns stored values and register cells. -/
structure SerialPackedBoostWorkspace (A : Type*) where
  arithmetic : BinaryWork A
  peakModelBits : ℕ
  validationBufferBits : ℕ

def serialStreamingPackedBoostRun {n w : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds) :
    SerialPackedBoostWorkspace (PackedBoostState n w) :=
  let out := streamingPackedBoostRunWith order cfg (serialPackedBoostValidator cfg) weak η f rounds s draws
  ⟨out.arithmetic,out.peakModelBits,packedBoostValidationBuffer w cfg⟩

theorem packedBoostValidationBuffer_spec {Ω : Type*} {w : ℕ} (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (program : List (BinaryScoreMove Ω w))
    (f : Ω → BinaryFraction w) (tape : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (move : BinaryScoreMove Ω w) :
    (packedSerialBoostTest cfg η threshold program f tape move).peakRegisterBits ≤
      packedBoostValidationBuffer w cfg :=
  (packedSerialBoostTest_spec cfg η threshold program f tape move).2

/-- The actual serial booster has the same packed program, and its measured
arithmetic gates do not increase. The workspace bound includes the live
candidate, retained program and one validation buffer. Input draw tapes and
the supplied weak learner's private arithmetic workspace lie outside it. -/
theorem serialStreamingPackedBoostRun_spec {n w K : ℕ} {Seed : Type*} (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (weak : PackedWeakSearch n w Seed) (η : BinaryFraction w)
    (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds)
    (hFit : ∀ g seed m, (weak g seed).value = some m → (PackedBoostMove.weak m.2).Within order K)
    (hProg : ∀ move ∈ s.program, move.Within order K) :
    let out := serialStreamingPackedBoostRun order cfg weak η f rounds s draws
    let eager := packedBoostRun order cfg weak η f rounds s draws
    out.arithmetic.value = eager.value ∧ out.arithmetic.gates ≤ eager.gates ∧
      out.peakModelBits+out.validationBufferBits ≤
        (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w)+packedBoostValidationBuffer w cfg := by
  obtain ⟨hv,hg,hp⟩ := streamingPackedBoostRun_spec order cfg weak η f rounds s draws hFit hProg
  simp only [serialStreamingPackedBoostRun,serialPackedBoostValidator_eq]
  exact ⟨hv,hg,Nat.add_le_add_right hp _⟩

end LeanPapers.LowRankCuts
