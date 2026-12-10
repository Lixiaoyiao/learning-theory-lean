import LeanPapers.LowRankCuts.PackedSpectralEstimatorScratch

/-! Use the profiled covariance and terminal estimators throughout actual
weak training, with the comparison-accounted Jacobi retention backend. -/

namespace LeanPapers.LowRankCuts

structure SpectralEstimatorWork (A : Type*) where
  arithmetic : BinaryWork A
  peakEstimatorBits : ℕ
  peakRetentionBits : ℕ

def packedSpectralPrefixWithEstimatorWorkspace {n j d w m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j+1) m b) (K : ℕ) :
    SpectralEstimatorWork (Option (BinaryMatrix (2*d) (min (2*d) K) w)) :=
  let cov := packedCovarianceEstimatorWorkspace order hj g archive pool K
  let rot := packedRetainedColumnsWithComparisonStorage cov.arithmetic.value K
  let ret := rot.retention
  ⟨⟨ret.arithmetic.value,cov.arithmetic.gates+ret.arithmetic.gates+ret.matrixReadBits+ret.matrixWrittenBits+
    ret.indexReadBits+ret.indexWrittenBits⟩,
    cov.peakRegisterBits,ret.peakMatrixAndRegisterBits+ret.peakIndexBits+rot.comparisonScratchBits⟩

theorem packedSpectralPrefixWithEstimatorWorkspace_spec {n j d w m b K : ℕ} (order : Equiv.Perm (Fin n))
    (hj : j < n) (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) {archive : BinaryPrefixArchive w j d}
    (hRanks : archive.RanksAtMost K) (pool : CutPool n (j+1) m b) :
    let out := packedSpectralPrefixWithEstimatorWorkspace order hj g archive pool K
    out.arithmetic = (indexedPackedSpectralPrefixStepWithComparison order hj g archive pool K).arithmetic ∧
      out.peakEstimatorBits ≤ packedCovarianceEstimatorBits j K w m b ∧
      out.peakRetentionBits ≤ jacobiRetentionPhasePeak (2*d) w K := by
  have hc := (packedCovarianceEstimatorWorkspace_spec order hj g archive pool K).1
  refine ⟨?_,packedCovarianceEstimatorWorkspace_bound order hj g hRanks pool,?_⟩
  · simp only [packedSpectralPrefixWithEstimatorWorkspace,indexedPackedSpectralPrefixStepWithComparison,hc]
  · exact packedRetainedColumnsWithComparisonStorage_peak
      (packedCovarianceEstimatorWorkspace order hj g archive pool K).arithmetic.value K

def indexedPrefixEstimatorPeak (K w m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => max (indexedPrefixEstimatorPeak K w m b j) (packedCovarianceEstimatorBits j K w m b)

def binarySampledPrefixWithEstimatorWorkspace {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) : (j : ℕ) → j ≤ n → PrefixTape n m b j →
      SpectralEstimatorWork (Option (BinaryPrefixArchive w j (retainedDimension K j)))
  | 0, _, _ => ⟨⟨some .start,0⟩,0,0⟩
  | j+1,hj,z =>
    let prev := binarySampledPrefixWithEstimatorWorkspace order g j (by omega) z.1
    match prev.arithmetic.value with
    | none => ⟨⟨none,prev.arithmetic.gates⟩,prev.peakEstimatorBits,prev.peakRetentionBits⟩
    | some archive =>
      let next := packedSpectralPrefixWithEstimatorWorkspace order hj g archive z.2 K
      ⟨⟨next.arithmetic.value.map (archive.extend ·),prev.arithmetic.gates+next.arithmetic.gates⟩,
        max prev.peakEstimatorBits next.peakEstimatorBits,max prev.peakRetentionBits next.peakRetentionBits⟩

private theorem comparisonPrefixRanks {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (hK : 0 < K)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) {a : BinaryPrefixArchive w j (retainedDimension K j)}
    (ha : (binarySampledPrefixWithComparisonWorkspace (K := K) order g j hj z).arithmetic.value = some a) :
    a.RanksAtMost K := by
  have he := (binarySampledPrefixWithComparisonWorkspace_spec (K := K) order g j hj z).1
  have hP := (binarySampledPrefixWithIndexedRetention_extra (K := K) order g j hj z).value
  exact binarySampledPrefixWithPackedAccess_ranksAtMost order g hK j hj z
    (hP.symm.trans ((congrArg BinaryWork.value he).symm.trans ha))

theorem binarySampledPrefixWithEstimatorWorkspace_spec {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (hK : 0 < K) (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    let out := binarySampledPrefixWithEstimatorWorkspace (K := K) order g j hj z
    out.arithmetic = (binarySampledPrefixWithComparisonWorkspace (K := K) order g j hj z).arithmetic ∧
      out.peakEstimatorBits ≤ indexedPrefixEstimatorPeak K w m b j ∧
      out.peakRetentionBits ≤ indexedPrefixRetentionPeak K w j := by
  induction j with
  | zero => exact ⟨rfl,le_rfl,le_rfl⟩
  | succ j ih =>
    have hj₀ : j ≤ n := by omega
    have hj₁ : j < n := by omega
    obtain ⟨hv,he,hr⟩ := ih hj₀ z.1
    cases ha : (binarySampledPrefixWithComparisonWorkspace (K := K) order g j hj₀ z.1).arithmetic.value with
    | none =>
      simp only [binarySampledPrefixWithEstimatorWorkspace,binarySampledPrefixWithComparisonWorkspace,hv,ha,true_and]
      exact ⟨he.trans (le_max_left _ _),hr.trans (le_max_left _ _)⟩
    | some a =>
      have hRanks := comparisonPrefixRanks order g hK j hj₀ z.1 ha
      obtain ⟨hs,hse,hsr⟩ := packedSpectralPrefixWithEstimatorWorkspace_spec order hj₁ g hRanks z.2
      simp only [binarySampledPrefixWithEstimatorWorkspace,binarySampledPrefixWithComparisonWorkspace,hv,ha,hs,true_and]
      exact ⟨max_le_max he hse,max_le_max hr hsr⟩

def binaryTrainPackedWeakWithEstimatorWorkspace {n K w c d m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    SpectralEstimatorWork (Option (PackedTerminalModel n (retainedDimension K n) w)) :=
  let prefixRun := binarySampledPrefixWithEstimatorWorkspace (K := K) order g n (Nat.le_succ n) seed.1
  match prefixRun.arithmetic.value with
  | none => ⟨⟨none,prefixRun.arithmetic.gates⟩,prefixRun.peakEstimatorBits,prefixRun.peakRetentionBits⟩
  | some a =>
    let co := packedTerminalEstimatorWorkspace order g a seed.2 K
    let out := PackedTerminalModel.pack a co.arithmetic.value
    ⟨⟨some out,prefixRun.arithmetic.gates+co.arithmetic.gates+2*out.payloadBits⟩,
      max prefixRun.peakEstimatorBits co.peakRegisterBits,prefixRun.peakRetentionBits⟩

theorem binaryTrainPackedWeakWithEstimatorWorkspace_spec {n K w c d m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (hK : 0 < K) (seed : PrefixTape (n+1) c d n × Samples (Samples (Cube (Fin (n+1))) m) b) :
    let out := binaryTrainPackedWeakWithEstimatorWorkspace (K := K) order g seed
    out.arithmetic = (binaryTrainPackedWeakWithComparisonWorkspace (K := K) order g seed).arithmetic ∧
      out.peakEstimatorBits ≤ max (indexedPrefixEstimatorPeak K w c d n) (packedTerminalEstimatorBits n K w m b) ∧
      out.peakRetentionBits ≤ indexedPrefixRetentionPeak K w n := by
  obtain ⟨hv,he,hr⟩ := binarySampledPrefixWithEstimatorWorkspace_spec order g hK n (Nat.le_succ n) seed.1
  cases ha : (binarySampledPrefixWithComparisonWorkspace (K := K) order g n (Nat.le_succ n) seed.1).arithmetic.value with
  | none =>
    simp only [binaryTrainPackedWeakWithEstimatorWorkspace,binaryTrainPackedWeakWithComparisonWorkspace,hv,ha,true_and]
    exact ⟨he.trans (le_max_left _ _),hr⟩
  | some a =>
    have hRanks := comparisonPrefixRanks order g hK n (Nat.le_succ n) seed.1 ha
    have hc := (packedTerminalEstimatorWorkspace_spec order g a seed.2 K).1
    have hp := packedTerminalEstimatorWorkspace_bound order g hRanks seed.2
    simp only [binaryTrainPackedWeakWithEstimatorWorkspace,binaryTrainPackedWeakWithComparisonWorkspace,hv,ha,hc,true_and]
    exact ⟨max_le_max he hp,hr⟩

def estimatorWorkspacePackedSpectralWeakSearch (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) : PackedWeakSearch n w (RationalSweepSeed n R ε) := fun g seed =>
  let K := rationalSweepWidth (n+1) R ε
  let out := binaryTrainPackedWeakWithEstimatorWorkspace (K := K) order g seed
  ⟨out.arithmetic.value.map (fun m => ⟨retainedDimension K n,m⟩),out.arithmetic.gates⟩

def calibratedSpectralEstimatorBits (n R : ℕ) (ε : ℚ) (w : ℕ) : ℕ :=
  let K := rationalSweepWidth (n+1) R ε
  let d := rationalSweepTerminalDim n R ε
  max (indexedPrefixEstimatorPeak K w (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K) n)
    (packedTerminalEstimatorBits n K w (rationalBlockSamples (rationalTerminalTolerance d ε))
      (sweepConfidenceBlocks d))

theorem estimatorWorkspacePackedSpectralWeakSearch_capacity (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (seed : RationalSweepSeed n R ε) :
    let K := rationalSweepWidth (n+1) R ε
    let out := binaryTrainPackedWeakWithEstimatorWorkspace (K := K) order g seed
    out.peakEstimatorBits ≤ calibratedSpectralEstimatorBits n R ε w ∧
      out.peakRetentionBits ≤ indexedPrefixRetentionPeak K w n := by
  have hK : 0 < rationalSweepWidth (n+1) R ε := by unfold rationalSweepWidth; omega
  exact (binaryTrainPackedWeakWithEstimatorWorkspace_spec order g hK seed).2

theorem estimatorWorkspacePackedSpectralWeakSearch_eq (n R : ℕ) (ε : ℚ) {w : ℕ}
    (order : Equiv.Perm (Fin (n+1))) :
    estimatorWorkspacePackedSpectralWeakSearch n R ε (w := w) order = comparisonPackedSpectralWeakSearch n R ε order := by
  have hK : 0 < rationalSweepWidth (n+1) R ε := by unfold rationalSweepWidth; omega
  funext g seed
  simp only [estimatorWorkspacePackedSpectralWeakSearch,comparisonPackedSpectralWeakSearch,
    (binaryTrainPackedWeakWithEstimatorWorkspace_spec order g hK seed).1]

end LeanPapers.LowRankCuts
