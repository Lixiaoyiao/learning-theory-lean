import LeanPapers.LowRankCuts.IndexedPackedSpectralCapacity
import LeanPapers.LowRankCuts.SerialSpectralDrawTape

/-! Replay the actual indexed spectral booster directly from a sequential
Boolean draw tape, keeping one decoded round's draw records at a time. -/

namespace LeanPapers.LowRankCuts

structure SpectralTapeReplay (A : Type*) where
  training : BinaryWork (Option A)
  tapeReads : ℕ
  peakDecodedBits : ℕ
  peakModelBits : ℕ

/-- Execute the indexed streaming learner on each round read from the
remaining tape. The counters track tape cells inspected, decoded draw bits
and the learner's current and candidate model payload. -/
def indexedPackedSpectralReplay (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) :
    ℕ → PackedBoostState n w → List Bool → SpectralTapeReplay (PackedBoostState n w)
  | 0, s, _ => ⟨⟨some s,0⟩,0,0,packedBoostPayloadBits s.program⟩
  | k+1, s, bits =>
    let read := (rationalSpectralRoundBitTape n R ε cfg).read bits
    match read.value with
    | none => ⟨⟨none,0⟩,read.scanned,0,packedBoostPayloadBits s.program⟩
    | some (round,rest) =>
      let head := indexedSerialStreamingPackedSpectralRun n R ε order cfg η f 1 s (round,PUnit.unit)
      let tail := indexedPackedSpectralReplay n R ε order cfg η f k head.arithmetic.value rest
      ⟨⟨tail.training.value,head.arithmetic.gates+tail.training.gates⟩,
        read.scanned+tail.tapeReads,max read.scanned tail.peakDecodedBits,max head.peakModelBits tail.peakModelBits⟩

/-- Sequential replay is exact on encoded input records and consumes their
bits without reading a following suffix. Model and validation bounds are
those of the underlying indexed learner. -/
theorem indexedPackedSpectralReplay_spec (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (suffix : List Bool)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds)
    (hProg : ∀ move ∈ s.program, move.Within order (rationalSweepWidth (n+1) R ε)) :
    let K := rationalSweepWidth (n+1) R ε
    let code := rationalSpectralRoundBitTape n R ε cfg
    let tape := (code.samples rounds).encode draws
    let out := indexedPackedSpectralReplay n R ε order cfg η f rounds s (tape ++ suffix)
    let eager := packedBoostRun order cfg (packedSpectralWeakSearch n R ε order) η f rounds s draws
    out.training.value = some eager.value ∧
      out.training.gates ≤ eager.gates+rounds*(cfg.weakCalls*indexedPrefixExtra K w n) ∧
      out.tapeReads = rounds*code.width ∧ out.peakDecodedBits ≤ code.width ∧
      out.peakModelBits+packedBoostValidationBuffer w cfg ≤
        (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w)+packedBoostValidationBuffer w cfg := by
  let K := rationalSweepWidth (n+1) R ε
  let code := rationalSpectralRoundBitTape n R ε cfg
  let weak : PackedWeakSearch n w (RationalSweepSeed n R ε) := packedSpectralWeakSearch n R ε order
  let C := cfg.weakCalls*indexedPrefixExtra K w n
  let W := 2+packedTerminalPayloadBound n K w
  let B := packedBoostValidationBuffer w cfg
  dsimp only
  induction rounds generalizing s with
  | zero =>
    have he := indexedSerialStreamingPackedSpectralRun_capacity n R ε order cfg η f 0 s draws hProg
    exact ⟨rfl,by simp [indexedPackedSpectralReplay,packedBoostRun],(Nat.zero_mul _).symm,
      Nat.zero_le _,he.2.2⟩
  | succ k ih =>
    have hd : code.read ((code.samples (k+1)).encode draws ++ suffix) =
        ⟨some (draws.1,(code.samples k).encode draws.2 ++ suffix),code.width⟩ := by
      change code.read ((code.encode draws.1 ++ (code.samples k).encode draws.2) ++ suffix) = _
      rw [List.append_assoc,code.read_encode]
    let head := indexedSerialStreamingPackedSpectralRun n R ε order cfg η f 1 s (draws.1,PUnit.unit)
    let eager := packedBoostStep order cfg weak η f s draws.1
    have hHead := indexedSerialStreamingPackedSpectralRun_capacity n R ε order cfg η f 1 s
      (draws.1,PUnit.unit) hProg
    have hv : head.arithmetic.value = eager.value := hHead.1
    have hg : head.arithmetic.gates ≤ eager.gates+C := by
      have ha := hHead.2.1
      change head.arithmetic.gates ≤ (eager.gates+0)+1*C at ha
      simpa only [add_zero,one_mul] using ha
    have hp : head.peakModelBits+B ≤ (s.program.length+1)*W+B := hHead.2.2
    have ⟨hlen,hinv⟩ := packedBoostStep_invariant order cfg weak η f s draws.1
      (fun g seed _ hm => packedSpectralWeakSearch_within n R ε order g seed hm) hProg
    have hFit : ∀ m ∈ head.arithmetic.value.program, m.Within order K := hv.symm ▸ hinv
    have hLen : head.arithmetic.value.program.length ≤ s.program.length+1 := hv.symm ▸ hlen
    obtain ⟨hTV,hTG,hTR,hTD,hTP⟩ := ih head.arithmetic.value draws.2 hFit
    dsimp only [code] at hd
    simp only [indexedPackedSpectralReplay,hd,packedBoostRun]
    change _ = some (packedBoostRun order cfg weak η f k eager.value draws.2).value ∧ _
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [← hv]
      exact hTV
    · change head.arithmetic.gates +
        (indexedPackedSpectralReplay n R ε order cfg η f k head.arithmetic.value
          ((code.samples k).encode draws.2 ++ suffix)).training.gates ≤
        eager.gates+(packedBoostRun order cfg weak η f k eager.value draws.2).gates+(k+1)*C
      rw [← hv,Nat.succ_mul]
      change _ ≤ (packedBoostRun order cfg weak η f k head.arithmetic.value draws.2).gates+k*C at hTG
      exact (add_cost_le hg hTG).trans_eq (by omega)
    · change code.width+(indexedPackedSpectralReplay n R ε order cfg η f k head.arithmetic.value
        ((code.samples k).encode draws.2 ++ suffix)).tapeReads = (k+1)*code.width
      rw [hTR,Nat.succ_mul,add_comm]
    · exact max_le le_rfl hTD
    · change max head.peakModelBits _+B ≤ (s.program.length+(k+1))*W+B
      apply Nat.add_le_add_right
      apply max_le
      · exact (Nat.le_of_add_le_add_right hp).trans (Nat.mul_le_mul_right W (by omega))
      · exact (Nat.le_of_add_le_add_right hTP).trans (Nat.mul_le_mul_right W (by omega))

/-- Actual execution from the resident bit input, starting with an empty
model. The bound charges the original tape, one decoded round, retained
and candidate model payload, and the shared validation buffer. -/
theorem indexedPackedSpectralReplay_empty_capacity (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    let K := rationalSweepWidth (n+1) R ε
    let s : PackedBoostState n w := ⟨[],false⟩
    let tape := ((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws
    let out := indexedPackedSpectralReplay n R ε order cfg η f rounds s tape
    let eager := packedBoostRun order cfg (packedSpectralWeakSearch n R ε order) η f rounds s draws
    out.training.value = some eager.value ∧
      out.training.gates+out.tapeReads ≤
        eager.gates+rounds*(cfg.weakCalls*indexedPrefixExtra K w n)+rounds*rationalSpectralRoundBits n R ε cfg ∧
      tape.length+out.peakDecodedBits+out.peakModelBits+packedBoostValidationBuffer w cfg ≤
        (rounds+1)*rationalSpectralRoundBits n R ε cfg+
        rounds*(2+packedTerminalPayloadBound n K w)+packedBoostValidationBuffer w cfg := by
  obtain ⟨hv,hg,hr,hd,hp⟩ := indexedPackedSpectralReplay_spec n R ε order cfg η f rounds
    ⟨[],false⟩ [] draws (by simp)
  simp only [List.append_nil,List.length_nil,zero_add,rationalSpectralRoundBitTape_width] at hv hg hr hd hp
  refine ⟨hv,Nat.add_le_add hg hr.le,?_⟩
  dsimp only
  rw [rationalSpectralTrainingTape_length,Nat.succ_mul]
  omega

end LeanPapers.LowRankCuts
