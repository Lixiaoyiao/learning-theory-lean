import LeanPapers.LowRankCuts.SerialPackedBoostWorkspace
import LeanPapers.LowRankCuts.SerialJacobiRetainedIndexStorage

/-! Use the fixed-width retained-index selector in every sampled spectral
prefix, then run the actual serial streaming packed booster. -/

namespace LeanPapers.LowRankCuts

def indexedRetainedExtraSteps (m w K : ℕ) : ℕ :=
  let τ := jacobiSweepTolerance K
  let rounds := m^2*dyadicCount (4/τ^2)
  let M := matrixTapePayload m m w
  let W := unsignedBits m
  let k := min m K
  (rounds*packedJacobiRunReadStep m w+m*M) +
    (2*M+rounds*packedJacobiRunWriteStep m w+m*registerCellWidth w) +
    ((8*m^2+m)*W+k*(m*W)) + ((8*m^2+2*m)*W+(m*W+k*(W+1)))

/-- Use packed covariance estimation as before, and keep the indexed
Jacobi column-selection result. The legacy counter here includes data
transport in addition to Boolean arithmetic. -/
def indexedPackedSpectralPrefixStepOn {n j d w m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j+1) m b) (K : ℕ) : BinaryWork (Option (BinaryMatrix (2*d) (min (2*d) K) w)) :=
  let cov := packedStageCovariance order hj g archive pool
  let rot := packedRetainedColumnsWithIndexStorage cov.value K
  ⟨rot.arithmetic.value,cov.gates+rot.arithmetic.gates+rot.matrixReadBits+rot.matrixWrittenBits+
    rot.indexReadBits+rot.indexWrittenBits⟩

theorem indexedPackedSpectralPrefixStepOn_extra {n j d w m b : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n) (g : Cube (Fin n) → BinaryWork (BinaryFraction w))
    (archive : BinaryPrefixArchive w j d) (pool : CutPool n (j+1) m b) (K : ℕ) :
    BinaryWork.Extra (indexedPackedSpectralPrefixStepOn order hj g archive pool K)
      (packedSpectralPrefixStepOn order hj g archive pool K) (indexedRetainedExtraSteps (2*d) w K) := by
  let cov := packedStageCovariance order hj g archive pool
  let pick := packedRetainedColumnsWithIndexStorage cov.value K
  let base := packedRetainedColumnsOn cov.value K
  obtain ⟨hnew,hMR,hMW,_,hIR,hIW,_,_⟩ := packedRetainedColumnsWithIndexStorage_spec cov.value K
  have hold := (packedRetainedColumnsOn_spec cov.value K).1
  have hsame : pick.arithmetic = base.arithmetic := hnew.trans hold.symm
  have hBudget : pick.matrixReadBits+pick.matrixWrittenBits+pick.indexReadBits+pick.indexWrittenBits ≤
      indexedRetainedExtraSteps (2*d) w K :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hMR hMW) hIR) hIW
  refine ⟨?_,?_⟩
  · change pick.arithmetic.value = base.arithmetic.value
    rw [hsame]
  · change cov.gates+pick.arithmetic.gates+pick.matrixReadBits+pick.matrixWrittenBits+pick.indexReadBits+
      pick.indexWrittenBits ≤ cov.gates+base.arithmetic.gates+base.readBits+base.writtenBits+_
    rw [hsame]
    omega

def indexedPrefixExtra (K w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => indexedPrefixExtra K w j+indexedRetainedExtraSteps (2*retainedDimension K j) w K

def binarySampledPrefixWithIndexedRetention {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → BinaryWork (Option (BinaryPrefixArchive w j (retainedDimension K j)))
  | 0, _, _ => ⟨some .start,0⟩
  | j+1,hj,z =>
    let prev := binarySampledPrefixWithIndexedRetention order g j (by omega) z.1
    match prev.value with
    | none => ⟨none,prev.gates⟩
    | some a =>
      let next := indexedPackedSpectralPrefixStepOn order hj g a z.2 K
      ⟨next.value.map (a.extend ·),prev.gates+next.gates⟩

theorem binarySampledPrefixWithIndexedRetention_extra {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    BinaryWork.Extra (binarySampledPrefixWithIndexedRetention (K := K) order g j hj z)
      (binarySampledPrefixWithPackedAccess (K := K) order g j hj z) (indexedPrefixExtra K w j) := by
  induction j with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ j ih =>
    have hj₀ : j ≤ n := by omega
    have hj₁ : j < n := by omega
    have hprev := ih hj₀ z.1
    cases ha : (binarySampledPrefixWithPackedAccess (K := K) order g j hj₀ z.1).value with
    | none =>
      have hNew : (binarySampledPrefixWithIndexedRetention (K := K) order g j hj₀ z.1).value = none :=
        hprev.value.trans ha
      refine ⟨?_,?_⟩
      · simp only [binarySampledPrefixWithIndexedRetention,binarySampledPrefixWithPackedAccess,hNew,ha]
      · simp only [binarySampledPrefixWithIndexedRetention,binarySampledPrefixWithPackedAccess,hNew,ha,indexedPrefixExtra]
        exact hprev.cost.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    | some a =>
      have hNew : (binarySampledPrefixWithIndexedRetention (K := K) order g j hj₀ z.1).value = some a :=
        hprev.value.trans ha
      have hNext := indexedPackedSpectralPrefixStepOn_extra order hj₁ g a z.2 K
      refine ⟨?_,?_⟩
      · simp only [binarySampledPrefixWithIndexedRetention,binarySampledPrefixWithPackedAccess,hNew,ha,hNext.value]
      · simp only [binarySampledPrefixWithIndexedRetention,binarySampledPrefixWithPackedAccess,hNew,ha,indexedPrefixExtra]
        exact add_cost_le hprev.cost hNext.cost

def binaryTrainPackedWeakWithIndexedRetention {n K w c d m b : ℕ} (order : Equiv.Perm (Fin (n+1)))
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    BinaryWork (Option (PackedTerminalModel n (retainedDimension K n) w)) :=
  let train := binarySampledPrefixWithIndexedRetention (K := K) order g n (Nat.le_succ n) seed.1
  match train.value with
  | none => ⟨none,train.gates⟩
  | some a =>
    let co := packedTerminalCoefficientsWithAccess order g a seed.2
    let out := PackedTerminalModel.pack a co.value
    ⟨some out,train.gates+co.gates+2*out.payloadBits⟩

theorem binaryTrainPackedWeakWithIndexedRetention_extra {n K w c d m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    BinaryWork.Extra (binaryTrainPackedWeakWithIndexedRetention (K := K) order g seed)
      (binaryTrainPackedWeakWithAccess (K := K) order g seed) (indexedPrefixExtra K w n) := by
  have h := binarySampledPrefixWithIndexedRetention_extra (K := K) order g n (Nat.le_succ n) seed.1
  cases ha : (binarySampledPrefixWithPackedAccess (K := K) order g n (Nat.le_succ n) seed.1).value with
  | none =>
    have hNew : (binarySampledPrefixWithIndexedRetention (K := K) order g n (Nat.le_succ n) seed.1).value =
      none := h.value.trans ha
    exact ⟨by simp only [binaryTrainPackedWeakWithIndexedRetention,binaryTrainPackedWeakWithAccess,hNew,ha],
      by simpa only [binaryTrainPackedWeakWithIndexedRetention,binaryTrainPackedWeakWithAccess,hNew,ha] using h.cost⟩
  | some a =>
    have hNew : (binarySampledPrefixWithIndexedRetention (K := K) order g n (Nat.le_succ n) seed.1).value =
      some a := h.value.trans ha
    refine ⟨?_,?_⟩
    · simp only [binaryTrainPackedWeakWithIndexedRetention,binaryTrainPackedWeakWithAccess,hNew,ha]
    · simp only [binaryTrainPackedWeakWithIndexedRetention,binaryTrainPackedWeakWithAccess,hNew,ha]
      have hCost := h.cost
      omega

/-- Calibrate the tape as in the packed spectral learner, using the indexed
retention variant at every prefix. -/
def indexedPackedSpectralWeakSearch (n R : ℕ) (ε : ℚ) {w : ℕ} (order : Equiv.Perm (Fin (n+1))) :
    PackedWeakSearch n w (RationalSweepSeed n R ε) := fun g seed =>
  let K := rationalSweepWidth (n+1) R ε
  let out := binaryTrainPackedWeakWithIndexedRetention (K := K) order g seed
  ⟨out.value.map (fun m => ⟨retainedDimension K n,m⟩),out.gates⟩

theorem indexedPackedSpectralWeakSearch_extra (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : RationalSweepSeed n R ε) :
    BinaryWork.Extra (indexedPackedSpectralWeakSearch n R ε order g seed)
      (packedSpectralWeakSearch n R ε order g seed) (indexedPrefixExtra (rationalSweepWidth (n+1) R ε) w n) := by
  have h := binaryTrainPackedWeakWithIndexedRetention_extra (K := rationalSweepWidth (n+1) R ε)
    order g seed
  refine ⟨?_,h.cost⟩
  simp only [indexedPackedSpectralWeakSearch,packedSpectralWeakSearch,h.value]

private theorem packedCandidates_backend_extra {n w C : ℕ} {Seed : Type*}
    (fresh old : PackedWeakSearch n w Seed)
    (h : ∀ g seed, BinaryWork.Extra (fresh g seed) (old g seed) C)
    (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w)) (a : ℕ) (seeds : Samples Seed a) :
    BinaryWork.Extra (packedBoostCandidates fresh g a seeds) (packedBoostCandidates old g a seeds) (a*C) := by
  let conv (x : BinaryWork (Option (Σ r, PackedTerminalModel n r w))) := packedWeakCandidate x.value
  have he : (conv ∘ fresh g) = (conv ∘ old g) := by
    funext s
    exact congrArg packedWeakCandidate (h g s).value
  refine ⟨?_,?_⟩
  · change PackedBoostMove.correctSign :: (sampleValues (fresh g) a seeds).map conv =
      PackedBoostMove.correctSign :: (sampleValues (old g) a seeds).map conv
    rw [sampleValues_map,sampleValues_map,he]
  · simp only [packedBoostCandidates,sampleValues_map]
    exact sampledGateCount_extra (fresh g) (old g) C a seeds (fun s => (h g s).cost)

private theorem packedSelect_backend_extra {n w C : ℕ} {Seed : Type*}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (fresh old : PackedWeakSearch n w Seed)
    (h : ∀ g seed, BinaryWork.Extra (fresh g seed) (old g seed) C)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) :
    BinaryWork.Extra (packedBoostSelect order cfg fresh η f s d)
      (packedBoostSelect order cfg old η f s d) (cfg.weakCalls*C) := by
  have hc := packedCandidates_backend_extra fresh old h
    (binaryBoostResidual η (s.program.map (PackedBoostMove.toChargedBinary order)) f) cfg.weakCalls d.1
  refine ⟨?_,?_⟩
  · simp only [packedBoostSelect,hc.value]
  · simp only [packedBoostSelect,hc.value]
    have hb := hc.cost
    omega

private theorem packedStep_backend_extra {n w C : ℕ} {Seed : Type*}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (fresh old : PackedWeakSearch n w Seed)
    (h : ∀ g seed, BinaryWork.Extra (fresh g seed) (old g seed) C)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w) (s : PackedBoostState n w)
    (d : RationalBoostRound (Cube (Fin (n+1))) Seed cfg) :
    BinaryWork.Extra (packedBoostStep order cfg fresh η f s d)
      (packedBoostStep order cfg old η f s d) (cfg.weakCalls*C) := by
  have hs := packedSelect_backend_extra order cfg fresh old h η f s d
  cases hstop : s.stopped with
  | true => exact ⟨by simp [packedBoostStep,hstop],by simp [packedBoostStep,hstop]⟩
  | false =>
    refine ⟨?_,?_⟩
    · simp only [packedBoostStep,hstop,Bool.false_eq_true,if_false,hs.value]
    · simpa only [packedBoostStep,hstop,Bool.false_eq_true,if_false] using hs.cost

private theorem packedRun_backend_extra {n w C : ℕ} {Seed : Type*}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (fresh old : PackedWeakSearch n w Seed)
    (h : ∀ g seed, BinaryWork.Extra (fresh g seed) (old g seed) C)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w) (t : Samples (RationalBoostRound (Cube (Fin (n+1))) Seed cfg) rounds) :
    BinaryWork.Extra (packedBoostRun order cfg fresh η f rounds s t)
      (packedBoostRun order cfg old η f rounds s t) (rounds*(cfg.weakCalls*C)) := by
  induction rounds generalizing s with
  | zero => exact ⟨rfl,by simp [packedBoostRun]⟩
  | succ j ih =>
    have hStep := packedStep_backend_extra order cfg fresh old h η f s t.1
    have hTail := ih (packedBoostStep order cfg old η f s t.1).value t.2
    refine ⟨?_,?_⟩
    · simp only [packedBoostRun,hStep.value,hTail.value]
    · simp only [packedBoostRun,hStep.value]
      exact (add_cost_le hStep.cost hTail.cost).trans_eq (by ring)

/-- The serial streaming training loop with the actual indexed spectral
retention backend. The returned state, validator and streaming candidate
management are those of the existing serial packed run. -/
def indexedSerialStreamingPackedSpectralRun (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    SerialPackedBoostWorkspace (PackedBoostState n w) :=
  serialStreamingPackedBoostRun order cfg (indexedPackedSpectralWeakSearch n R ε order) η f rounds s draws

/-- Every retained-index weak call preserves its existing packed model,
so streaming preserves the eager packed state. The charged work increases
by at most one indexed prefix budget per attempted weak model. The stated
workspace includes model and validation buffers, while the weak trainer's
matrix, index and arithmetic workspaces have their own models. -/
theorem indexedSerialStreamingPackedSpectralRun_spec (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (cfg : RationalBoostParameters)
    (η : BinaryFraction w) (f : Cube (Fin (n+1)) → BinaryFraction w)
    (rounds : ℕ) (s : PackedBoostState n w)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds)
    (hFit : ∀ g seed m, (packedSpectralWeakSearch n R ε (w := w) order g seed).value = some m →
      (PackedBoostMove.weak m.2).Within order (rationalSweepWidth (n+1) R ε))
    (hProg : ∀ move ∈ s.program, move.Within order (rationalSweepWidth (n+1) R ε)) :
    let K := rationalSweepWidth (n+1) R ε
    let out := indexedSerialStreamingPackedSpectralRun n R ε order cfg η f rounds s draws
    let eager := packedBoostRun order cfg (packedSpectralWeakSearch n R ε order) η f rounds s draws
    out.arithmetic.value = eager.value ∧
      out.arithmetic.gates ≤ eager.gates+rounds*(cfg.weakCalls*indexedPrefixExtra K w n) ∧
      out.peakModelBits+out.validationBufferBits ≤
        (s.program.length+rounds)*(2+packedTerminalPayloadBound n K w)+packedBoostValidationBuffer w cfg := by
  let K := rationalSweepWidth (n+1) R ε
  let fresh : PackedWeakSearch n w (RationalSweepSeed n R ε) :=
    indexedPackedSpectralWeakSearch n R ε order
  let old : PackedWeakSearch n w (RationalSweepSeed n R ε) := packedSpectralWeakSearch n R ε order
  have hfit (g) (seed) (m) (hm : (fresh g seed).value = some m) :
      (PackedBoostMove.weak m.2).Within order K := by
    exact hFit g seed m ((indexedPackedSpectralWeakSearch_extra n R ε order g seed).value.symm.trans hm)
  obtain ⟨hv,hg,hp⟩ := serialStreamingPackedBoostRun_spec order cfg fresh η f rounds s draws hfit hProg
  have he := packedRun_backend_extra order cfg fresh old (indexedPackedSpectralWeakSearch_extra n R ε order)
    η f rounds s draws
  exact ⟨hv.trans he.value,hg.trans he.cost,hp⟩

end LeanPapers.LowRankCuts
