import LeanPapers.LowRankCuts.BinaryCovariance

/-! A sampled covariance feeds the binary diagonalizer directly at one width. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def binaryPrefixStepOn {n j d w m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j + 1) m b) (K : ℕ) :
    BinaryWork (Option (BinaryMatrix (2 * d) (min (2 * d) K) w)) :=
  let cov := binaryStageCovarianceOn order hj g archive pool
  let retain := binaryRetainedColumnsOn cov.value K
  ⟨retain.value, cov.gates + retain.gates⟩

def binaryPrefixStep {n j d w m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (p : PrefixChain j d)
    (pool : CutPool n (j + 1) m b) (K : ℕ) :=
  binaryPrefixStepOn order hj g (BinaryPrefixArchive.encode w p) pool K

def binaryPrefixStepWidth (j K u m : ℕ) : ℕ :=
  let d := 2 * retainedDimension K j
  let e := covarianceDenExponent K j u + unsignedBits m
  binaryCovarianceRegisterWidth j K u m + binaryJacobiSweepWidthPoly d K e (2 * (j + 1))

def binaryPrefixStepGateBound (j K w m b U : ℕ) : ℕ :=
  let d := 2 * retainedDimension K j
  (2 * K) ^ 2 * binaryMedianSampledWorkGateBound w m b (binaryCovarianceDrawGateBound j K w U) +
    (jacobiRoundsBound d K * binaryJacobiUpdateGateBound d w (jacobiDepthBound d K) +
      d ^ 2 * (binaryComparisonGateBound w + 1))

theorem binarySampledPrefixStepOn_polynomial {n j K w m b U : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m)
    (z : PrefixTape n m b j) (pool : CutPool n (j + 1) m b) (hgates : ∀ x, (g x).gates ≤ U)
    {E : ℤ} (hE : 0 < E) {u : ℕ} (hcap : E ≤ (2 : ℤ) ^ u)
    (hclear : ∀ x, ClearsDenominator E (g₀ x)) (hw : binaryPrefixStepWidth j K u m ≤ w)
    (archive : BinaryPrefixArchive w j (retainedDimension K j))
    (ha : archive.Encodes (sampleRationalPrefix n K m b order g₀ j hj.le z)) :
    let p := sampleRationalPrefix n K m b order g₀ j hj.le z
    let cov := rationalStageCovariance order hj g₀ p pool
    let out := binaryPrefixStepOn order hj g archive pool K
    ∃ R, out.value = some R ∧ R.Represents (rationalRetainedColumns cov K) ∧
      out.gates ≤ binaryPrefixStepGateBound j K w m b U := by
  let p := sampleRationalPrefix n K m b order g₀ j hj.le z
  let cov := rationalStageCovariance order hj g₀ p pool
  let C := binaryStageCovarianceOn order hj g archive pool
  let d := 2 * retainedDimension K j
  let e := covarianceDenExponent K j u + unsignedBits m
  have hwc : binaryCovarianceRegisterWidth j K u m ≤ w := by dsimp only [binaryPrefixStepWidth] at hw; omega
  have hwj : binaryJacobiSweepWidthPoly d K e (2 * (j + 1)) ≤ w := by
    dsimp only [binaryPrefixStepWidth, d, e] at hw ⊢
    omega
  obtain ⟨hc, hcg, F, hF, hFc, hclearF, hmagF⟩ := binarySampledCovarianceOn_polynomial order hj g g₀
    hG hg hK hm z pool hgates hE hcap hclear hwc archive ha
  obtain ⟨R, hr, he, hrg⟩ := binaryRetainedColumnsOn_spec hK cov hF hFc hclearF hmagF
    ((binaryJacobiSweepWidth_le d K e (2 * (j + 1))).trans hwj) C.value hc
  exact ⟨R, hr, he, Nat.add_le_add hcg hrg⟩

theorem binarySampledPrefixStep_polynomial {n j K w m b U : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m)
    (z : PrefixTape n m b j) (pool : CutPool n (j + 1) m b) (hgates : ∀ x, (g x).gates ≤ U)
    {E : ℤ} (hE : 0 < E) {u : ℕ} (hcap : E ≤ (2 : ℤ) ^ u)
    (hclear : ∀ x, ClearsDenominator E (g₀ x)) (hw : binaryPrefixStepWidth j K u m ≤ w) :
    let p := sampleRationalPrefix n K m b order g₀ j hj.le z
    let cov := rationalStageCovariance order hj g₀ p pool
    let out := binaryPrefixStep order hj g p pool K
    ∃ R, out.value = some R ∧ R.Represents (rationalRetainedColumns cov K) ∧
      out.gates ≤ binaryPrefixStepGateBound j K w m b U := by
  have hw' : prefixFeatureRegisterWidth j K (jacobiDenominatorBits (2 * K) K) ≤ w := by
    dsimp only [binaryPrefixStepWidth, binaryCovarianceRegisterWidth] at hw
    omega
  exact binarySampledPrefixStepOn_polynomial order hj g g₀ hG hg hK hm z pool hgates hE hcap hclear hw _
    (BinaryPrefixArchive.encode_spec (sampleRationalPrefix_mapBounds hK order g₀ j hj.le z) hw')

end LeanPapers.LowRankCuts
