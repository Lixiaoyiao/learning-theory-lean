import LeanPapers.LowRankCuts.BytePackedTape
import LeanPapers.LowRankCuts.PackedSpectralWeakEstimatorWorkspace
import LeanPapers.LowRankCuts.ScratchPackedBoostTraining

/-! Tail-recursive tape learning with the verified sampled arithmetic, packed
spectral estimators, Jacobi retention, and validation scratch regions. -/

namespace LeanPapers.LowRankCuts

private structure ReplayCounters where
  gates : ℕ
  reads : ℕ
  decoded : ℕ
  models : ℕ

private def prefixCounters {A : Type} (acc : ReplayCounters) (run : SpectralTapeReplay A) : SpectralTapeReplay A :=
  ⟨⟨run.training.value,acc.gates+run.training.gates⟩,acc.reads+run.tapeReads,
    max acc.decoded run.peakDecodedBits,max acc.models run.peakModelBits⟩

private def fullScratchSpectralRound (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (round : RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) :
    SerialPackedBoostWorkspace (PackedBoostState n w) :=
  scratchSampleStreamingPackedBoostRun order cfg (estimatorWorkspacePackedSpectralWeakSearch n R ε order)
    η f 1 (rationalSweepWidth (n+1) R ε) s (round,PUnit.unit)

private theorem fullScratchSpectralRound_eq (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (round : RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) :
    let curr := fullScratchSpectralRound n R ε order cfg η f s round
    let prev := indexedSerialStreamingPackedSpectralRun n R ε order cfg η f 1 s (round,PUnit.unit)
    curr.arithmetic = prev.arithmetic ∧ curr.peakModelBits = prev.peakModelBits := by
  let base : PackedWeakSearch n w (RationalSweepSeed n R ε) := indexedPackedSpectralWeakSearch n R ε order
  let val : PackedBoostValidator n w cfg := fun η t p f d m => (packedSerialBoostTest cfg η t p f d m).arithmetic
  have hVal : val = binaryBoostTest cfg := by
    funext η t p f d m
    exact (packedSerialBoostTest_spec cfg η t p f d m).1
  unfold fullScratchSpectralRound scratchSampleStreamingPackedBoostRun
    indexedSerialStreamingPackedSpectralRun serialStreamingPackedBoostRun
  rw [scratchSamplePackedRunCore_exact,estimatorWorkspacePackedSpectralWeakSearch_eq,comparisonPackedSpectralWeakSearch_eq]
  change (streamingPackedBoostRun order cfg base η f 1 s (round,PUnit.unit)).arithmetic =
    (streamingPackedBoostRunWith order cfg val base η f 1 s (round,PUnit.unit)).arithmetic ∧
    (streamingPackedBoostRun order cfg base η f 1 s (round,PUnit.unit)).peakModelBits =
      (streamingPackedBoostRunWith order cfg val base η f 1 s (round,PUnit.unit)).peakModelBits
  rw [hVal]
  exact ⟨rfl,rfl⟩

private def fullScratchSpectralReplayLoop (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) :
    ℕ → PackedBoostState n w → List Bool → ReplayCounters → SpectralTapeReplay (PackedBoostState n w)
  | 0, s, _, acc => ⟨⟨some s,acc.gates⟩,acc.reads,acc.decoded,max acc.models (packedBoostPayloadBits s.program)⟩
  | k+1, s, bits, acc =>
    let read := (rationalSpectralRoundBitTape n R ε cfg).read bits
    match read.value with
    | none => ⟨⟨none,acc.gates⟩,acc.reads+read.scanned,acc.decoded,max acc.models (packedBoostPayloadBits s.program)⟩
    | some (round,rest) =>
      let head := fullScratchSpectralRound n R ε order cfg η f s round
      fullScratchSpectralReplayLoop n R ε order cfg η f k head.arithmetic.value rest
        ⟨acc.gates+head.arithmetic.gates,acc.reads+read.scanned,
          max acc.decoded read.scanned,max acc.models head.peakModelBits⟩

/-- Execute from the encoded training tape, replacing the round state and
advancing the input pointer at the tail call. -/
def fullScratchSpectralReplay (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (bits : List Bool) : SpectralTapeReplay (PackedBoostState n w) :=
  fullScratchSpectralReplayLoop n R ε order cfg η f rounds s bits ⟨0,0,0,0⟩

private theorem fullScratchSpectralReplayLoop_eq (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (bits : List Bool) (acc : ReplayCounters) :
    fullScratchSpectralReplayLoop n R ε order cfg η f rounds s bits acc =
      prefixCounters acc (indexedPackedSpectralReplay n R ε order cfg η f rounds s bits) := by
  induction rounds generalizing s bits acc with
  | zero => simp [fullScratchSpectralReplayLoop,indexedPackedSpectralReplay,prefixCounters]
  | succ k ih =>
    cases h : ((rationalSpectralRoundBitTape n R ε cfg).read bits).value with
    | none => simp [fullScratchSpectralReplayLoop,indexedPackedSpectralReplay,h,prefixCounters]
    | some p =>
      obtain ⟨round,rest⟩ := p
      obtain ⟨ha,hp⟩ := fullScratchSpectralRound_eq n R ε order cfg η f s round
      simp only [fullScratchSpectralReplayLoop,indexedPackedSpectralReplay,h,ha,hp,ih,prefixCounters]
      simp only [add_assoc,max_assoc]

theorem fullScratchSpectralReplay_eq (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (bits : List Bool) :
    fullScratchSpectralReplay n R ε order cfg η f rounds s bits =
      indexedPackedSpectralReplay n R ε order cfg η f rounds s bits := by
  rw [fullScratchSpectralReplay,fullScratchSpectralReplayLoop_eq]
  cases indexedPackedSpectralReplay n R ε order cfg η f rounds s bits with
  | mk training reads decoded models => cases training; simp [prefixCounters]

/-- Reusable scratch charged on top of model and input tapes. The estimator
and retained-column phases are sequential. Evaluator scratch is included
while a weak draw is evaluated, as well as during validation. -/
def fullScratchSpectralPhaseBits (n R : ℕ) (ε : ℚ) (w : ℕ) (cfg : RationalBoostParameters) : ℕ :=
  let K := rationalSweepWidth (n+1) R ε
  max (scratchSamplePackedValidationBuffer n K w cfg)
    (max (calibratedSpectralEstimatorBits n R ε w+scratchPackedEvaluatorBuffer n K w)
      (indexedPrefixRetentionPeak K w n))

/-- Every kernel that can be called inside a decoded round fits the shared
phase. During an estimate the residual's region is reserved concurrently
with the estimator's region. -/
def FullScratchSpectralRoundFits (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (round : RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) : Prop :=
  let K := rationalSweepWidth (n+1) R ε
  let phase := fullScratchSpectralPhaseBits n R ε w cfg
  let residual := fun x => (scratchPackedBoostResidual order η s.program f x).arithmetic
  let threshold := scratchCheckedOperation .add η η
  (∀ seed : RationalSweepSeed n R ε,
    let weak := binaryTrainPackedWeakWithEstimatorWorkspace (K := K) order residual seed
    weak.peakEstimatorBits+scratchPackedEvaluatorBuffer n K w ≤ phase ∧ weak.peakRetentionBits ≤ phase) ∧
  (∀ x, (scratchPackedBoostResidual order η s.program f x).peakBits ≤ scratchPackedEvaluatorBuffer n K w) ∧
  (∀ move : PackedBoostMove n w, move.Within order K → ∀ x,
    (scratchSamplePackedBoostTest order cfg η threshold.arithmetic.value s.program f round.2 move).peakRegisterBits+
      (scratchPackedValidationSample order η s.program f move x).peakBits+threshold.peakBits ≤ phase)

theorem fullScratchSpectralRound_fits (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (round : RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg)
    (hProg : ∀ move ∈ s.program, move.Within order (rationalSweepWidth (n+1) R ε)) :
    FullScratchSpectralRoundFits n R ε order cfg η f s round := by
  let K := rationalSweepWidth (n+1) R ε
  let phase := fullScratchSpectralPhaseBits n R ε w cfg
  refine ⟨fun seed => ?_,fun x => ?_,fun move hm x => ?_⟩
  · have hw := estimatorWorkspacePackedSpectralWeakSearch_capacity n R ε order
      (fun x => (scratchPackedBoostResidual order η s.program f x).arithmetic) seed
    refine ⟨(Nat.add_le_add_right hw.1 _).trans ?_,hw.2.trans ?_⟩
    · change calibratedSpectralEstimatorBits n R ε w+scratchPackedEvaluatorBuffer n K w ≤ phase
      exact (le_max_left _ _).trans (le_max_right _ _)
    · change indexedPrefixRetentionPeak K w n ≤ phase
      exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (scratchPackedBoostResidual_spec order η s.program f x hProg).2.trans (le_max_left _ _)
  · let threshold := scratchCheckedOperation .add η η
    have ⟨hV,hSample⟩ := scratchSamplePackedBoostTest_workspace order cfg η threshold.arithmetic.value
      s.program f round.2 move hProg hm
    have hThreshold := (scratchCheckedOperation_spec .add η η).2
    exact (Nat.add_le_add (Nat.add_le_add hV (hSample x)) hThreshold).trans (le_max_left _ _)

/-- Workspaces at every successfully decoded round along the actual tail
execution, with the existing model capacity invariant. -/
def fullScratchSpectralRoundsFit (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) :
    ℕ → PackedBoostState n w → List Bool → Prop
  | 0, _, _ => True
  | k+1, s, bits =>
    match (rationalSpectralRoundBitTape n R ε cfg).read bits |>.value with
    | none => True
    | some (round,rest) =>
      FullScratchSpectralRoundFits n R ε order cfg η f s round ∧
        fullScratchSpectralRoundsFit n R ε order cfg η f k
          (fullScratchSpectralRound n R ε order cfg η f s round).arithmetic.value rest

theorem fullScratchSpectralRoundsFit_of_program (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (bits : List Bool)
    (hProg : ∀ move ∈ s.program, move.Within order (rationalSweepWidth (n+1) R ε)) :
    fullScratchSpectralRoundsFit n R ε order cfg η f rounds s bits := by
  induction rounds generalizing s bits with
  | zero => trivial
  | succ k ih =>
    cases h : ((rationalSpectralRoundBitTape n R ε cfg).read bits).value with
    | none => simp [fullScratchSpectralRoundsFit,h]
    | some p =>
      obtain ⟨round,rest⟩ := p
      simp only [fullScratchSpectralRoundsFit,h]
      refine ⟨fullScratchSpectralRound_fits n R ε order cfg η f s round hProg,?_⟩
      apply ih
      have he := (fullScratchSpectralRound_eq n R ε order cfg η f s round).1
      have hv := (indexedSerialStreamingPackedSpectralRun_capacity n R ε order cfg η f 1 s
        (round,PUnit.unit) hProg).1
      have hEager : (fullScratchSpectralRound n R ε order cfg η f s round).arithmetic.value =
          (packedBoostStep order cfg (packedSpectralWeakSearch n R ε order) η f s round).value :=
        (congrArg BinaryWork.value he).trans hv
      rw [hEager]
      exact (packedBoostStep_invariant order cfg (packedSpectralWeakSearch n R ε order) η f s round
        (fun g seed _ hm => packedSpectralWeakSearch_within n R ε order g seed hm) hProg).2

/-- The actual decoder, evaluator, spectral fit, and validator use one shared
phase budget. This bound counts the resident encoded input, one decoded
round, model cells and the regions proved for the called arithmetic kernels. -/
theorem fullScratchSpectralReplay_empty_capacity (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    let K := rationalSweepWidth (n+1) R ε
    let s : PackedBoostState n w := ⟨[],false⟩
    let tape := ((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws
    let out := fullScratchSpectralReplay n R ε order cfg η f rounds s tape
    let eager := packedBoostRun order cfg (packedSpectralWeakSearch n R ε order) η f rounds s draws
    let phase := fullScratchSpectralPhaseBits n R ε w cfg
    out.training.value = some eager.value ∧
      out.training.gates+out.tapeReads ≤
        eager.gates+rounds*(cfg.weakCalls*indexedPrefixExtra K w n)+rounds*rationalSpectralRoundBits n R ε cfg ∧
      tape.length+out.peakDecodedBits+out.peakModelBits+phase ≤
        (rounds+1)*rationalSpectralRoundBits n R ε cfg+
        rounds*(2+packedTerminalPayloadBound n K w)+phase ∧
      fullScratchSpectralRoundsFit n R ε order cfg η f rounds s tape := by
  obtain ⟨hv,hg,hp⟩ := indexedPackedSpectralReplay_empty_capacity n R ε order cfg η f rounds draws
  simp only [fullScratchSpectralReplay_eq]
  exact ⟨hv,hg,by omega,fullScratchSpectralRoundsFit_of_program n R ε order cfg η f rounds _ _ (by simp)⟩


/-- Read one round from the native byte array at the given logical cursor.
The fixed-width decoder sees only this round's bit segment. -/
private def readBytePackedRound {A : Type} (code : FixedTapeCode A)
    (tape : BytePackedTape) (cursor : ℕ) : SerialAccess (Option (A × ℕ)) :=
  let chunk := tape.readTail code.width cursor
  ⟨chunk.value.bind (fun (bits,next) => ((code.read bits).value.map (fun (draw,_) => (draw,next)))),
    chunk.scanned⟩

private theorem readBytePackedRound_encode {A : Type} (code : FixedTapeCode A)
    (draw : A) (pre rest : List Bool) :
    readBytePackedRound code (BytePackedTape.pack (pre ++ code.encode draw ++ rest)) pre.length =
      ⟨some (draw,pre.length+code.width),code.width⟩ := by
  have hs := BytePackedTape.read_pack_segment pre (code.encode draw) rest
  rw [code.encode_length] at hs
  have hd : code.read (code.encode draw) = ⟨some (draw,[]),code.width⟩ := by
    simpa only [List.append_nil] using code.read_encode draw []
  simp only [readBytePackedRound,BytePackedTape.readTail_eq,hs,hd,Option.bind_some,Option.map_some]

private def bytePackedSpectralReplayLoop (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (tape : BytePackedTape) :
    ℕ → PackedBoostState n w → ℕ → ReplayCounters → SpectralTapeReplay (PackedBoostState n w)
  | 0, s, _, acc =>
    ⟨⟨some s,acc.gates⟩,acc.reads,acc.decoded,max acc.models (packedBoostPayloadBits s.program)⟩
  | k+1, s, cursor, acc =>
    let read := readBytePackedRound (rationalSpectralRoundBitTape n R ε cfg) tape cursor
    match read.value with
    | none =>
      ⟨⟨none,acc.gates⟩,acc.reads+read.scanned,acc.decoded,max acc.models (packedBoostPayloadBits s.program)⟩
    | some (round,next) =>
      let head := fullScratchSpectralRound n R ε order cfg η f s round
      bytePackedSpectralReplayLoop n R ε order cfg η f tape k head.arithmetic.value next
        ⟨acc.gates+head.arithmetic.gates,acc.reads+read.scanned,
          max acc.decoded read.scanned,max acc.models head.peakModelBits⟩

/-- Run the same full-scratch learner from a resident native byte array.
The loop advances a bit cursor, decoding one round at a time. -/
def bytePackedSpectralReplay (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (tape : BytePackedTape) : SpectralTapeReplay (PackedBoostState n w) :=
  bytePackedSpectralReplayLoop n R ε order cfg η f tape rounds s 0 ⟨0,0,0,0⟩

/-- Execute from an externally supplied native byte buffer. A length check
precedes the replay of the requested number of fixed-width records. -/
def bytePackedSpectralReplayFromBytes (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (bytes : ByteArray) :
    Option (SpectralTapeReplay (PackedBoostState n w)) :=
  (BytePackedTape.checked bytes (rounds*rationalSpectralRoundBits n R ε cfg)).map
    (bytePackedSpectralReplay n R ε order cfg η f rounds s)

private theorem bytePackedSpectralReplayLoop_encode (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (pre rest : List Bool) (acc : ReplayCounters)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    let code := rationalSpectralRoundBitTape n R ε cfg
    bytePackedSpectralReplayLoop n R ε order cfg η f
      (BytePackedTape.pack (pre ++ (code.samples rounds).encode draws ++ rest))
      rounds s pre.length acc =
    fullScratchSpectralReplayLoop n R ε order cfg η f rounds s ((code.samples rounds).encode draws ++ rest) acc := by
  let code := rationalSpectralRoundBitTape n R ε cfg
  dsimp only
  induction rounds generalizing s pre rest acc with
  | zero => rfl
  | succ k ih =>
    let tail := (code.samples k).encode draws.2
    have hSegment : (code.samples (k+1)).encode draws = code.encode draws.1 ++ tail := rfl
    have hByte : readBytePackedRound code (BytePackedTape.pack (pre ++ (code.samples (k+1)).encode draws ++ rest))
          pre.length = ⟨some (draws.1,pre.length+code.width),code.width⟩ := by
      rw [hSegment]
      simpa only [List.append_assoc] using readBytePackedRound_encode code draws.1 pre (tail ++ rest)
    have hList : code.read ((code.samples (k+1)).encode draws ++ rest) =
        ⟨some (draws.1,tail ++ rest),code.width⟩ := by
      rw [hSegment,List.append_assoc,code.read_encode]
    change bytePackedSpectralReplayLoop n R ε order cfg η f
      (BytePackedTape.pack (pre ++ (code.samples (k+1)).encode draws ++ rest))
      (k+1) s pre.length acc =
      fullScratchSpectralReplayLoop n R ε order cfg η f (k+1) s ((code.samples (k+1)).encode draws ++ rest) acc
    rw [bytePackedSpectralReplayLoop,fullScratchSpectralReplayLoop]
    dsimp only [code] at hByte hList
    rw [hByte,hList]
    simp only [hSegment,← List.append_assoc]
    let head := fullScratchSpectralRound n R ε order cfg η f s draws.1
    let next : ReplayCounters :=
      ⟨acc.gates+head.arithmetic.gates,acc.reads+code.width,
        max acc.decoded code.width,max acc.models head.peakModelBits⟩
    simpa only [List.length_append,FixedTapeCode.encode_length] using
      ih head.arithmetic.value (pre ++ code.encode draws.1) rest next draws.2

/-- On any valid training prefix, the native-byte execution has precisely
the same output, operation counters and round/model payload as bit replay. -/
theorem bytePackedSpectralReplay_encode (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (rest : List Bool)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    let bits := ((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws ++ rest
    bytePackedSpectralReplay n R ε order cfg η f rounds s (BytePackedTape.pack bits) =
      fullScratchSpectralReplay n R ε order cfg η f rounds s bits := by
  simpa only [bytePackedSpectralReplay,fullScratchSpectralReplay,List.nil_append,List.length_nil] using
    bytePackedSpectralReplayLoop_encode n R ε order cfg η f rounds s [] rest ⟨0,0,0,0⟩ draws

theorem bytePackedSpectralReplayFromBytes_encode (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ)
    (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    let bits := ((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws
    bytePackedSpectralReplayFromBytes n R ε order cfg η f rounds s (BytePackedTape.pack bits).bytes =
      some (fullScratchSpectralReplay n R ε order cfg η f rounds s bits) := by
  have hRun := bytePackedSpectralReplay_encode n R ε order cfg η f rounds s [] draws
  simp only [List.append_nil] at hRun
  dsimp only
  rw [bytePackedSpectralReplayFromBytes,← rationalSpectralTrainingTape_length n R ε cfg rounds draws,
    BytePackedTape.checked_pack,Option.map_some,hRun]

/-- Starting with an empty model, the native-byte input uses exactly the
number of UInt8 payload slots needed for the encoded training rounds. The
normal execution consumes precisely the valid bits. -/
theorem bytePackedSpectralReplay_empty_spec (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    let s : PackedBoostState n w := ⟨[],false⟩
    let bits := ((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws
    let tape := BytePackedTape.pack bits
    let out := bytePackedSpectralReplay n R ε order cfg η f rounds s tape
    let eager := packedBoostRun order cfg (packedSpectralWeakSearch n R ε order) η f rounds s draws
    tape.bytes.size = tapeByteCount (rounds*rationalSpectralRoundBits n R ε cfg) ∧
      out.training.value = some eager.value ∧
      out.tapeReads = rounds*rationalSpectralRoundBits n R ε cfg ∧
      out.peakDecodedBits ≤ rationalSpectralRoundBits n R ε cfg := by
  have hRun := bytePackedSpectralReplay_encode n R ε order cfg η f rounds ⟨[],false⟩ [] draws
  have hs := indexedPackedSpectralReplay_spec n R ε order cfg η f rounds ⟨[],false⟩ [] draws (by simp)
  simp only [List.append_nil,fullScratchSpectralReplay_eq] at hRun
  simp only [List.append_nil,rationalSpectralRoundBitTape_width] at hs
  dsimp only
  rw [hRun]
  refine ⟨?_,hs.1,hs.2.2.1,hs.2.2.2.1⟩
  rw [BytePackedTape.byteCount]
  change tapeByteCount (((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws).length = _
  rw [rationalSpectralTrainingTape_length]

/-- Every native byte fetched in round `j` lies inside the input buffer and
in the byte range covering that round's contiguous logical record. -/
theorem bytePackedSpectralReplay_round_address (n R : ℕ) (ε : ℚ)
    (cfg : RationalBoostParameters) (rounds j i : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds)
    (hj : j < rounds) (hi : i < rationalSpectralRoundBits n R ε cfg) :
    let width := rationalSpectralRoundBits n R ε cfg
    let tape := BytePackedTape.pack (((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws)
    let start := j*width
    start/8 ≤ (start+i)/8 ∧ (start+i)/8 ≤ (start+width-1)/8 ∧ (start+i)/8 < tape.bytes.size := by
  dsimp only
  apply BytePackedTape.read_window_address _ _ hi
  change j*rationalSpectralRoundBits n R ε cfg+rationalSpectralRoundBits n R ε cfg ≤
    (((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws).length
  rw [rationalSpectralTrainingTape_length,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hj


end LeanPapers.LowRankCuts

