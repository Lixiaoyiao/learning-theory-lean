import LeanPapers.LowRankCuts.IndexedComparisonTapeLearner
import LeanPapers.LowRankCuts.SerialPackedValidationFullScratch
import LeanPapers.LowRankCuts.SerialSpectralEstimatorDraws

/-! Evaluate the covariance and terminal estimators with checked scratch
register replay and serial comparisons. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def sampledSpectralEstimateBits (w m b : ℕ) : ℕ :=
  packedValidationEstimatePayload w m b + serialFractionComparisonPeakBits w + serialRegisterScratchArena w

private theorem spectralEstimatorVectorGet {n : ℕ} {A : Type*} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

/-- One scratch estimator is reused per covariance entry. The account
includes the input and packed archives, scalar tables and one draw's workspace. -/
def packedCovarianceEstimatorWorkspace {n j d w m b : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n) (g : Cube (Fin n) → BinaryWork (BinaryFraction w))
    (archive : BinaryPrefixArchive w j d) (pool : CutPool n (j+1) m b) (K : ℕ) :
    SerialKernelWork (BinaryMatrix (2*d) (2*d) w) :=
  let packed := PackedPrefixArchive.pack archive
  let table := Vector.ofFn fun i => Vector.ofFn fun k =>
    packedFullScratchEstimate w (fun z => (packedCovarianceDrawWithScratch order hj g packed i k z).arithmetic) m b pool
  let entry (i k : Fin (2*d)) := (table.get i).get k
  ⟨⟨fun i k => (entry i k).arithmetic.value,2*packed.payloadBits+∑ i,∑ k, (entry i k).arithmetic.gates⟩,
    ∑ i,∑ k, (entry i k).readBits,∑ i,∑ k, (entry i k).writtenBits,
    2*packed.payloadBits+2*(2*d)^2*registerCellWidth w+
      Finset.univ.sup (fun i => Finset.univ.sup (fun k => (entry i k).peakRegisterBits))+
      packedCovarianceSampleScratchBits K w⟩

theorem packedCovarianceEstimatorWorkspace_spec {n j d w m b : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n) (g : Cube (Fin n) → BinaryWork (BinaryFraction w))
    (archive : BinaryPrefixArchive w j d) (pool : CutPool n (j+1) m b) (K : ℕ) :
    let out := packedCovarianceEstimatorWorkspace order hj g archive pool K
    out.arithmetic = packedStageCovariance order hj g archive pool ∧
      out.peakRegisterBits ≤ 2*(PackedPrefixArchive.pack archive).payloadBits+
        2*(2*d)^2*registerCellWidth w+sampledSpectralEstimateBits w m b+packedCovarianceSampleScratchBits K w := by
  have ht (i k : Fin (2*d)) :=
    packedFullScratchEstimate_spec w
      (fun z => (packedCovarianceDrawWithScratch order hj g (PackedPrefixArchive.pack archive) i k z).arithmetic) m b pool
  have he (i k : Fin (2*d)) := (ht i k).1
  have hDraw (i k : Fin (2*d)) :
      (fun z => (packedCovarianceDrawWithScratch order hj g (PackedPrefixArchive.pack archive) i k z).arithmetic) =
        packedCovarianceDraw order hj g (PackedPrefixArchive.pack archive) i k :=
    funext (packedCovarianceDrawWithScratch_eq order hj g (PackedPrefixArchive.pack archive) i k)
  refine ⟨?_,?_⟩
  · simp only [packedCovarianceEstimatorWorkspace,packedStageCovariance,spectralEstimatorVectorGet,he]
    simp only [hDraw]
  · simp only [packedCovarianceEstimatorWorkspace,spectralEstimatorVectorGet]
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    exact Finset.sup_le (fun i _ => Finset.sup_le (fun k _ => (ht i k).2))

/-- Fit the actual coefficient vector using scratch replay, preserving the
packed feature reads and the original ordering of coefficient estimates. -/
def packedTerminalEstimatorWorkspace {n r w m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (archive : BinaryPrefixArchive w n r) (tape : Samples (Samples (Cube (Fin (n+1))) m) b) (K : ℕ) :
    SerialKernelWork (Vector (BinaryFraction w) (2*r)) :=
  let packed := PackedPrefixArchive.pack archive
  let table := Vector.ofFn fun i =>
    packedFullScratchEstimate w (fun z => (packedTerminalDrawWithScratch order g packed i z).arithmetic) m b tape
  let entry (i : Fin (2*r)) := table.get i
  ⟨⟨Vector.ofFn fun i => (entry i).arithmetic.value,2*packed.payloadBits+∑ i, (entry i).arithmetic.gates⟩,
    ∑ i, (entry i).readBits,∑ i, (entry i).writtenBits,
    2*packed.payloadBits+2*(2*r)*registerCellWidth w+Finset.univ.sup (fun i => (entry i).peakRegisterBits)+
      packedTerminalSampleScratchBits K w⟩

theorem packedTerminalEstimatorWorkspace_spec {n r w m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    (archive : BinaryPrefixArchive w n r) (tape : Samples (Samples (Cube (Fin (n+1))) m) b) (K : ℕ) :
    let out := packedTerminalEstimatorWorkspace order g archive tape K
    out.arithmetic = packedTerminalCoefficientsWithAccess order g archive tape ∧
      out.peakRegisterBits ≤ 2*(PackedPrefixArchive.pack archive).payloadBits+
        2*(2*r)*registerCellWidth w+sampledSpectralEstimateBits w m b+packedTerminalSampleScratchBits K w := by
  have ht (i : Fin (2*r)) :=
    packedFullScratchEstimate_spec w
      (fun z => (packedTerminalDrawWithScratch order g (PackedPrefixArchive.pack archive) i z).arithmetic) m b tape
  have he (i : Fin (2*r)) := (ht i).1
  have hDraw (i : Fin (2*r)) :
      (fun z => (packedTerminalDrawWithScratch order g (PackedPrefixArchive.pack archive) i z).arithmetic) =
        (fun z => binaryProductWork (g z) (packedTerminalFeatureWithAccess order (PackedPrefixArchive.pack archive) i z)) :=
    funext (packedTerminalDrawWithScratch_eq order g (PackedPrefixArchive.pack archive) i)
  refine ⟨?_,?_⟩
  · simp only [packedTerminalEstimatorWorkspace,packedTerminalCoefficientsWithAccess,spectralEstimatorVectorGet,he]
    simp only [hDraw]
  · simp only [packedTerminalEstimatorWorkspace,spectralEstimatorVectorGet]
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    exact Finset.sup_le (fun i _ => (ht i).2)

def packedCovarianceEstimatorBits (j K w m b : ℕ) : ℕ :=
  2*(j*matrixTapePayload (2*K) K w)+2*(2*K)^2*registerCellWidth w+sampledSpectralEstimateBits w m b+
    packedCovarianceSampleScratchBits K w

def packedTerminalEstimatorBits (n K w m b : ℕ) : ℕ :=
  2*(n*matrixTapePayload (2*K) K w)+2*(2*K)*registerCellWidth w+sampledSpectralEstimateBits w m b+
    packedTerminalSampleScratchBits K w

theorem packedCovarianceEstimatorWorkspace_bound {n j d K w m b : ℕ}
    (order : Equiv.Perm (Fin n)) (hj : j < n) (g : Cube (Fin n) → BinaryWork (BinaryFraction w))
    {archive : BinaryPrefixArchive w j d} (ha : archive.RanksAtMost K) (pool : CutPool n (j+1) m b) :
    (packedCovarianceEstimatorWorkspace order hj g archive pool K).peakRegisterBits ≤
      packedCovarianceEstimatorBits j K w m b := by
  have hr := ha.rank_le
  have h := (packedCovarianceEstimatorWorkspace_spec order hj g archive pool K).2
  apply h.trans
  unfold packedCovarianceEstimatorBits
  gcongr
  exact PackedPrefixArchive.pack_payloadBits_le_of_ranks ha

theorem packedTerminalEstimatorWorkspace_bound {n r K w m b : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w))
    {archive : BinaryPrefixArchive w n r} (ha : archive.RanksAtMost K)
    (tape : Samples (Samples (Cube (Fin (n+1))) m) b) :
    (packedTerminalEstimatorWorkspace order g archive tape K).peakRegisterBits ≤
      packedTerminalEstimatorBits n K w m b := by
  have hr := ha.rank_le
  have h := (packedTerminalEstimatorWorkspace_spec order g archive tape K).2
  apply h.trans
  unfold packedTerminalEstimatorBits
  gcongr
  exact PackedPrefixArchive.pack_payloadBits_le_of_ranks ha

end LeanPapers.LowRankCuts
