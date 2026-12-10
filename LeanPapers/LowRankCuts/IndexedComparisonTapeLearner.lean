import LeanPapers.LowRankCuts.IndexedPackedSpectralTapeRun
import LeanPapers.LowRankCuts.SerialJacobiComparisonPhase
import LeanPapers.LowRankCuts.SerialPackedValidationFullScratch

/-! The tape learner with serial comparison in both the spectral retention
phase and the validation phase. -/

namespace LeanPapers.LowRankCuts

def binaryTrainPackedWeakWithComparisonWorkspace {n K w c d m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    IndexedSpectralStepPhase (Option (PackedTerminalModel n (retainedDimension K n) w)) :=
  let prefixRun := binarySampledPrefixWithComparisonWorkspace (K := K) order g n (Nat.le_succ n) seed.1
  match prefixRun.arithmetic.value with
  | none => ⟨⟨none,prefixRun.arithmetic.gates⟩,prefixRun.retentionPhaseBits⟩
  | some a =>
    let co := packedTerminalCoefficientsWithAccess order g a seed.2
    let out := PackedTerminalModel.pack a co.value
    ⟨⟨some out,prefixRun.arithmetic.gates+co.gates+2*out.payloadBits⟩,prefixRun.retentionPhaseBits⟩

theorem binaryTrainPackedWeakWithComparisonWorkspace_spec {n K w c d m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    let out := binaryTrainPackedWeakWithComparisonWorkspace (K := K) order g seed
    out.arithmetic = binaryTrainPackedWeakWithIndexedRetention (K := K) order g seed ∧
      out.retentionPhaseBits ≤ indexedPrefixRetentionPeak K w n := by
  obtain ⟨hv,hp⟩ := binarySampledPrefixWithComparisonWorkspace_spec (K := K)
    order g n (Nat.le_succ n) seed.1
  cases ha : (binarySampledPrefixWithIndexedRetention (K := K) order g n (Nat.le_succ n) seed.1).value <;>
    simpa only [binaryTrainPackedWeakWithComparisonWorkspace,binaryTrainPackedWeakWithIndexedRetention,
      hv,ha,true_and] using hp

def comparisonPackedSpectralWeakSearch (n R : ℕ) (ε : ℚ) {w : ℕ} (order : Equiv.Perm (Fin (n+1))) :
    PackedWeakSearch n w (RationalSweepSeed n R ε) := fun g seed =>
  let K := rationalSweepWidth (n+1) R ε
  let out := binaryTrainPackedWeakWithComparisonWorkspace (K := K) order g seed
  ⟨out.arithmetic.value.map (fun m => ⟨retainedDimension K n,m⟩),out.arithmetic.gates⟩

theorem comparisonPackedSpectralWeakSearch_eq (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) :
    comparisonPackedSpectralWeakSearch n R ε (w := w) order = indexedPackedSpectralWeakSearch n R ε order := by
  funext g seed
  simp only [comparisonPackedSpectralWeakSearch,indexedPackedSpectralWeakSearch,
    (binaryTrainPackedWeakWithComparisonWorkspace_spec (K := rationalSweepWidth (n+1) R ε) order g seed).1]

private theorem comparisonScratchRound_eq (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (round : RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) :
    let old := indexedSerialStreamingPackedSpectralRun n R ε order cfg η f 1 s (round,PUnit.unit)
    let fresh := fullScratchStreamingPackedBoostRun order cfg (comparisonPackedSpectralWeakSearch n R ε order)
      η f 1 s (round,PUnit.unit)
    fresh.arithmetic = old.arithmetic ∧ fresh.peakModelBits = old.peakModelBits := by
  let oldV : PackedBoostValidator n w cfg := fun η t p f d m => (packedSerialBoostTest cfg η t p f d m).arithmetic
  let newV : PackedBoostValidator n w cfg := fun η t p f d m => (packedFullScratchBoostTest cfg η t p f d m).arithmetic
  have hV : newV = oldV := by
    funext h t p f d m
    exact (packedFullScratchBoostTest_spec cfg h t p f d m).1.trans (packedSerialBoostTest_spec cfg h t p f d m).1.symm
  let old := streamingPackedBoostRunWith order cfg oldV (indexedPackedSpectralWeakSearch n R ε order)
    η f 1 s (round,PUnit.unit)
  let fresh := streamingPackedBoostRunWith order cfg newV (comparisonPackedSpectralWeakSearch n R ε order)
    η f 1 s (round,PUnit.unit)
  change fresh.arithmetic = old.arithmetic ∧ fresh.peakModelBits = old.peakModelBits
  have he : fresh = old := by
    dsimp only [fresh,old]
    rw [hV,comparisonPackedSpectralWeakSearch_eq]
  rw [he]
  exact ⟨rfl,rfl⟩

/-- Decode one round at a time, using the actual comparison-accounted weak
trainer and validator on each decoded round. -/
def indexedComparisonSpectralReplay (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) :
    ℕ → PackedBoostState n w → List Bool → SpectralTapeReplay (PackedBoostState n w)
  | 0, s, _ => ⟨⟨some s,0⟩,0,0,packedBoostPayloadBits s.program⟩
  | k+1, s, bits =>
    let read := (rationalSpectralRoundBitTape n R ε cfg).read bits
    match read.value with
    | none => ⟨⟨none,0⟩,read.scanned,0,packedBoostPayloadBits s.program⟩
    | some (round,rest) =>
      let head := fullScratchStreamingPackedBoostRun order cfg (comparisonPackedSpectralWeakSearch n R ε order)
        η f 1 s (round,PUnit.unit)
      let tail := indexedComparisonSpectralReplay n R ε order cfg η f k head.arithmetic.value rest
      ⟨⟨tail.training.value,head.arithmetic.gates+tail.training.gates⟩,
        read.scanned+tail.tapeReads,max read.scanned tail.peakDecodedBits,max head.peakModelBits tail.peakModelBits⟩

theorem indexedComparisonSpectralReplay_eq (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (bits : List Bool) :
    indexedComparisonSpectralReplay n R ε order cfg η f rounds s bits =
      indexedPackedSpectralReplay n R ε order cfg η f rounds s bits := by
  induction rounds generalizing s bits with
  | zero => rfl
  | succ k ih =>
    cases h : ((rationalSpectralRoundBitTape n R ε cfg).read bits).value with
    | none => simp only [indexedComparisonSpectralReplay,indexedPackedSpectralReplay,h]
    | some p =>
      rcases p with ⟨round,rest⟩
      obtain ⟨ha,hp⟩ := comparisonScratchRound_eq n R ε order cfg η f s round
      simp only [indexedComparisonSpectralReplay,indexedPackedSpectralReplay,h,ha,hp,ih]

/-- The sequential tape learner, with the retained-matrix/index/comparison
phase workspace and comparator-aware validation buffer charged alongside
resident input, one decoded round and the retained and candidate models. -/
theorem indexedComparisonSpectralReplay_empty_capacity (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    let K := rationalSweepWidth (n+1) R ε
    let s : PackedBoostState n w := ⟨[],false⟩
    let tape := ((rationalSpectralRoundBitTape n R ε cfg).samples rounds).encode draws
    let out := indexedComparisonSpectralReplay n R ε order cfg η f rounds s tape
    let eager := packedBoostRun order cfg (packedSpectralWeakSearch n R ε order) η f rounds s draws
    let weakPhase := indexedPrefixRetentionPeak K w n
    let validation := packedFullScratchValidationBuffer w cfg
    out.training.value = some eager.value ∧
      out.training.gates+out.tapeReads ≤
        eager.gates+rounds*(cfg.weakCalls*indexedPrefixExtra K w n)+rounds*rationalSpectralRoundBits n R ε cfg ∧
      tape.length+out.peakDecodedBits+out.peakModelBits+validation+weakPhase ≤
        (rounds+1)*rationalSpectralRoundBits n R ε cfg+
        rounds*(2+packedTerminalPayloadBound n K w)+validation+weakPhase := by
  obtain ⟨hv,hg,hp⟩ := indexedPackedSpectralReplay_empty_capacity n R ε order cfg η f rounds draws
  simp only [indexedComparisonSpectralReplay_eq]
  exact ⟨hv,hg,by unfold packedFullScratchValidationBuffer packedScratchBoostValidationBuffer; omega⟩

end LeanPapers.LowRankCuts
