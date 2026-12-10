import LeanPapers.LowRankCuts.BinarySpectralBoost
import LeanPapers.LowRankCuts.HalfspaceWork

/-! Polynomial register widths for the actual binary trainer. -/

namespace LeanPapers.LowRankCuts

theorem unsignedBits_le_succ (n : ℕ) : unsignedBits n ≤ n + 1 :=
  Nat.add_le_add_right (Nat.log_le_self 2 n) 1

theorem unsignedBits_le_of_le_pow {n p : ℕ} (h : n ≤ 2 ^ p) : unsignedBits n ≤ p + 1 := by
  have hr := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide)] at hr
  exact Nat.add_le_add_right hr 1

theorem rationalTrainingStepBits_le (ε : ℚ) :
    unsignedBits (rationalTrainingParameters ε).step.den ≤ 2 * rationalInputDenBits ε + 18 := by
  have h : (rationalTrainingParameters ε).step.den ≤ 2 ^ (2 * rationalInputDenBits ε + 17) := by
    have hb := rationalAgnosticBoostStep_den_bound ε
    change ((rationalTrainingParameters ε).step.den : ℤ) ≤ (2 : ℤ) ^ (2 * rationalInputDenBits ε + 17) at hb
    exact_mod_cast hb
  exact (unsignedBits_le_of_le_pow h).trans_eq (by omega)

private theorem fractionWidth_mono {a b : ℕ} (h : a ≤ b) : fractionWidth a ≤ fractionWidth b := by
  unfold fractionWidth
  omega

private theorem matrixEntryRegisterWidth_le_of_log_bound (m p q u v : ℕ) :
    matrixEntryRegisterWidth m p q u v ≤ p + q + ((m + 1) + (u + v)) + 1 := by
  unfold matrixEntryRegisterWidth
  have h := unsignedBits_le_succ m
  omega

def polynomialPrefixFeatureWidth (n K P : ℕ) : ℕ := n * (P + (2 * K + 1)) + 2

theorem prefixFeatureRegisterWidth_le_poly (n K P : ℕ) :
    prefixFeatureRegisterWidth n K P ≤ polynomialPrefixFeatureWidth n K P := by
  unfold prefixFeatureRegisterWidth polynomialPrefixFeatureWidth
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (unsignedBits_le_succ _) _)) _

def polynomialCovarianceWidth (n K u C : ℕ) : ℕ :=
  let P := jacobiDenominatorBits (2 * K) K
  let W := 2 + u + n * P + (n + 1)
  polynomialPrefixFeatureWidth n K P + 16 * (fractionWidth W + 1) +
    (covarianceDenExponent K n u + ((C + 1) + 2 * (n + 1)) + 1)

theorem binaryCovarianceRegisterWidth_le_poly (n K u C : ℕ) :
    binaryCovarianceRegisterWidth n K u C ≤ polynomialCovarianceWidth n K u C := by
  let P := jacobiDenominatorBits (2 * K) K
  let W := 2 + u + n * P + (n + 1)
  have hW : RationalExpression.width (fractionWidth W) 4 ≤ 16 * (fractionWidth W + 1) := by
    simp only [RationalExpression.width, Nat.reducePow]
    rw [Nat.mul_comm 16]
    exact Nat.sub_le _ _
  have hc := unsignedBits_le_succ C
  exact Nat.add_le_add (Nat.add_le_add (prefixFeatureRegisterWidth_le_poly n K P) hW)
    (by omega : covarianceDenExponent K n u + (unsignedBits C + 2 * (n + 1)) + 1 ≤
      covarianceDenExponent K n u + ((C + 1) + 2 * (n + 1)) + 1)

def polynomialPrefixSweepWidth (n K u C : ℕ) : ℕ :=
  polynomialCovarianceWidth n K u C +
    binaryJacobiSweepWidthPoly (2 * K) K (covarianceDenExponent K n u + (C + 1)) (2 * (n + 1))

theorem binaryPrefixSweepWidth_le_poly (n K u C : ℕ) :
    binaryPrefixSweepWidth n K u C ≤ polynomialPrefixSweepWidth n K u C := by
  dsimp only [binaryPrefixSweepWidth, polynomialPrefixSweepWidth]
  apply Nat.add_le_add (binaryCovarianceRegisterWidth_le_poly n K u C)
  unfold binaryJacobiSweepWidthPoly
  have hc := unsignedBits_le_succ C
  gcongr

def polynomialTerminalWidth (n K u T : ℕ) : ℕ :=
  let P := jacobiDenominatorBits (2 * K) K
  let a := n * P
  let h := polynomialPrefixFeatureWidth n K P
  let q := u + a + (T + 1)
  h + (q + (n + 1) + 1) +
    (h + fractionWidth (q + a + ((2 * K + 1) + ((n + 1) + (n + 1))) + 1) + 2)

theorem binaryTerminalModelWidth_le_poly (n K u T : ℕ) :
    binaryTerminalModelWidth n K u T ≤ polynomialTerminalWidth n K u T := by
  let P := jacobiDenominatorBits (2 * K) K
  let a := n * P
  let q := u + a + (T + 1)
  let h := polynomialPrefixFeatureWidth n K P
  have hfeat : prefixFeatureRegisterWidth n K P ≤ h := prefixFeatureRegisterWidth_le_poly n K P
  have ht := unsignedBits_le_succ T
  have hq : u + a + unsignedBits T ≤ q := Nat.add_le_add_left ht _
  have hcoef : binaryTerminalCoefficientWidth n K u T ≤ h + (q + (n + 1) + 1) := by
    refine Nat.add_le_add hfeat ?_
    change u + a + (unsignedBits T + (n + 1)) + 1 ≤ _
    omega
  have hscore : binaryTerminalScoreWidth n K P (u + a + unsignedBits T) a ≤
      h + fractionWidth (q + a + ((2 * K + 1) + ((n + 1) + (n + 1))) + 1) + 2 := by
    refine Nat.add_le_add_right (Nat.add_le_add hfeat (fractionWidth_mono ?_)) _
    apply (matrixEntryRegisterWidth_le_of_log_bound (2 * K) (u + a + unsignedBits T) a (n + 1) (n + 1)).trans
    omega
  exact Nat.add_le_add hcoef hscore

def polynomialWeakWidth (n K u C T : ℕ) : ℕ :=
  polynomialPrefixSweepWidth (n + 1) K u C + polynomialTerminalWidth n K u T

theorem binaryWeakModelWidth_le_poly (n K u C T : ℕ) :
    binaryWeakModelWidth n K u C T ≤ polynomialWeakWidth n K u C T :=
  Nat.add_le_add (binaryPrefixSweepWidth_le_poly _ _ _ _) (binaryTerminalModelWidth_le_poly _ _ _ _)

theorem polynomialWeakWidth_mono {n K K' u u' C C' T T' : ℕ}
    (hK : K ≤ K') (hu : u ≤ u') (hC : C ≤ C') (hT : T ≤ T') :
    polynomialWeakWidth n K u C T ≤ polynomialWeakWidth n K' u' C' T' := by
  simp only [polynomialWeakWidth, polynomialPrefixSweepWidth, polynomialCovarianceWidth,
    polynomialTerminalWidth, polynomialPrefixFeatureWidth, covarianceDenExponent,
    binaryJacobiSweepWidthPoly, jacobiDenominatorBits, jacobiDepthBound, jacobiRoundsBound, fractionWidth]
  gcongr

/-- A polynomial in dimension, the spectral rank parameter, inverse
accuracy, and the precision of the supplied rational tolerance. -/
def polynomialSpectralBoostWidth (n R L e : ℕ) : ℕ :=
  let K := widthBound (n + 1) R L
  let C := covarianceSamplesBound K
  let T := terminalSamplesBound (2 * K) L
  let M := boostRoundsBound L
  let V := validationSamplesBound L
  let F := 2 + 2 * (n * jacobiDenominatorBits (2 * K) K) + (T + 1)
  let a := (2 * e + 18) + F
  let Q := M * a
  polynomialWeakWidth n K (Q + 1) C T +
    fractionWidth (fractionWidth (Q + a + 3)) +
    (2 * Q + F + 1 + (V + 1) + 1)

theorem spectralWeakFactorBits_le_poly (n R : ℕ) {ε : ℚ} (hε : 0 < ε) {L : ℕ}
    (hL : ε⁻¹ ≤ (L : ℚ)) :
    let K := widthBound (n + 1) R L
    let T := terminalSamplesBound (2 * K) L
    spectralWeakFactorBits n R ε ≤ 2 + 2 * (n * jacobiDenominatorBits (2 * K) K) + (T + 1) := by
  let K := widthBound (n + 1) R L
  let k := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let T := terminalSamplesBound (2 * K) L
  let t := rationalBlockSamples (rationalTerminalTolerance d ε)
  have hK : k ≤ K := rationalSweepWidth_polynomial _ _ hε L hL
  have hd : d ≤ 2 * K := (rationalSweepTerminalDim_le n R ε).trans (Nat.mul_le_mul_left 2 hK)
  have ht : t ≤ T := by
    apply (rationalTerminalSamples_polynomial d hε L hL).trans
    unfold T terminalSamplesBound
    gcongr
  have hden := jacobiDenominatorBits_mono (Nat.mul_le_mul_left 2 hK) hK
  change 2 + 2 * (n * jacobiDenominatorBits (2 * k) k) + unsignedBits t ≤ _
  have ht' := (unsignedBits_le_succ t).trans (Nat.add_le_add_right ht 1)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hden)) _) ht'

theorem binarySpectralBoostWidth_le_poly (n R : ℕ) {ε : ℚ} (hε : 0 < ε) {L e : ℕ}
    (hL : ε⁻¹ ≤ (L : ℚ)) (he : rationalInputDenBits ε ≤ e) :
    binarySpectralBoostWidth n R ε (rationalTrainingParameters ε) (rationalTrainingRounds ε) ≤
      polynomialSpectralBoostWidth n R L e := by
  let cfg := rationalTrainingParameters ε
  let M := rationalTrainingRounds ε
  let k := rationalSweepWidth (n + 1) R ε
  let d := rationalSweepTerminalDim n R ε
  let C₀ := rationalBlockSamples (rationalCovTolerance k)
  let T₀ := rationalBlockSamples (rationalTerminalTolerance d ε)
  let K := widthBound (n + 1) R L
  let C := covarianceSamplesBound K
  let T := terminalSamplesBound (2 * K) L
  let V := validationSamplesBound L
  let F := 2 + 2 * (n * jacobiDenominatorBits (2 * K) K) + (T + 1)
  let a := (2 * e + 18) + F
  let Q := boostRoundsBound L * a
  have hK : k ≤ K := rationalSweepWidth_polynomial _ _ hε L hL
  have hd : d ≤ 2 * K := (rationalSweepTerminalDim_le n R ε).trans (Nat.mul_le_mul_left 2 hK)
  have hC : C₀ ≤ C := by
    apply (rationalCovarianceSamples_polynomial k).trans
    unfold C covarianceSamplesBound
    gcongr
  have hT : T₀ ≤ T := by
    apply (rationalTerminalSamples_polynomial d hε L hL).trans
    unfold T terminalSamplesBound
    gcongr
  have hM : M ≤ boostRoundsBound L := rationalTrainingRounds_polynomial hε L hL
  have hV : cfg.blockSize ≤ V := rationalTrainingBlockSize_polynomial hε L hL
  have hF : spectralWeakFactorBits n R ε ≤ F := spectralWeakFactorBits_le_poly n R hε hL
  have ha : spectralBoostGrowthBits n R ε cfg ≤ a := by
    have hb := (rationalTrainingStepBits_le ε).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) 18)
    exact Nat.add_le_add hb hF
  have hQ : spectralBoostScoreExponent n R ε cfg M ≤ Q := Nat.mul_le_mul hM ha
  have hword : spectralBoostWordBits n R ε cfg M ≤ Q + a + 3 :=
    Nat.add_le_add_right (Nat.add_le_add hQ ha) 3
  have hval : spectralBoostValidationBits n R ε cfg M ≤ 2 * Q + F + 1 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 hQ) hF) 1
  have hWeak := (binaryWeakModelWidth_le_poly n k (spectralBoostScoreExponent n R ε cfg M + 1) C₀ T₀).trans
    (polynomialWeakWidth_mono hK (Nat.add_le_add_right hQ 1) hC hT)
  have hV' := (unsignedBits_le_succ cfg.blockSize).trans (Nat.add_le_add_right hV 1)
  exact Nat.add_le_add (Nat.add_le_add hWeak (fractionWidth_mono (fractionWidth_mono hword)))
    (Nat.add_le_add_right (Nat.add_le_add hval hV') 1)

theorem polynomialSpectralBoostWidth_mono_rank {n R R' L e : ℕ} (hR : R ≤ R') :
    polynomialSpectralBoostWidth n R L e ≤ polynomialSpectralBoostWidth n R' L e := by
  have hK : widthBound (n + 1) R L ≤ widthBound (n + 1) R' L := by
    unfold widthBound
    gcongr
  dsimp only [polynomialSpectralBoostWidth, fractionWidth]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply polynomialWeakWidth_mono hK
      all_goals
        simp only [covarianceSamplesBound, terminalSamplesBound, jacobiDenominatorBits,
          jacobiDepthBound, jacobiRoundsBound]
        gcongr
    · simp only [jacobiDenominatorBits, jacobiDepthBound, jacobiRoundsBound, terminalSamplesBound]
      gcongr
  · simp only [jacobiDenominatorBits, jacobiDepthBound, jacobiRoundsBound, terminalSamplesBound]
    gcongr

end LeanPapers.LowRankCuts
