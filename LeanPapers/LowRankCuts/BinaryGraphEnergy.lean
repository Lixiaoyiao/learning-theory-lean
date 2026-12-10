import LeanPapers.LowRankCuts.RationalEnergyGraph
import LeanPapers.LowRankCuts.BinarySpectralBoostBounds

/-! Binary energy estimates for the observed DNF graph. -/

namespace LeanPapers.LowRankCuts

variable {I : Type*} [DecidableEq I]

theorem rationalQueryDerivative_den_abs (i : I) (f : Cube I → ℚ) {D : ℤ}
    (hc : ∀ x, ClearsDenominator D (f x)) (hm : ∀ x, |f x| ≤ 1) (x : Cube I) :
    ClearsDenominator (D * 2) (rationalQueryDerivative i f x) ∧ |rationalQueryDerivative i f x| ≤ 1 := by
  constructor
  · unfold rationalQueryDerivative
    rw [sub_eq_add_neg]
    exact ((hc x).add (hc (flipBit i x)).neg).div_int 2
  · exact rationalResidual_abs_le_one f (fun y => f (flipBit i y)) x (hm x) (hm _)

def binaryQueryDerivative {w : ℕ} (i : I) (f : Cube I → BinaryWork (BinaryFraction w))
    (x : Cube I) : BinaryWork (BinaryFraction w) :=
  let a := f x
  let b := f (flipBit i x)
  let d := binaryResidualAt a.value b.value
  ⟨d.value, a.gates + b.gates + d.gates⟩

def binaryDerivativeGateBound (w G : ℕ) : ℕ := 2 * G + 2 * registerOperationGateBound w

theorem binaryQueryDerivative_spec {w p G : ℕ} (i : I) (f : Cube I → BinaryWork (BinaryFraction w))
    (f₀ : Cube I → ℚ) (hf : ∀ x, (f x).value.Valid ∧ (f x).value.interpret = f₀ x ∧ (f x).gates ≤ G)
    (hfits : ∀ x, RationalWordFits p (f₀ x)) (hp : 2 ≤ p) (hw : fractionWidth (fractionWidth p) ≤ w)
    (x : Cube I) :
    (binaryQueryDerivative i f x).value.Valid ∧
      (binaryQueryDerivative i f x).value.interpret = rationalQueryDerivative i f₀ x ∧
      (binaryQueryDerivative i f x).gates ≤ binaryDerivativeGateBound w G := by
  obtain ⟨ha, hae, hag⟩ := hf x
  obtain ⟨hb, hbe, hbg⟩ := hf (flipBit i x)
  obtain ⟨hv, he, hg⟩ := binaryResidualAt_spec (f x).value (f (flipBit i x)).value
    ha hb (hae.symm ▸ hfits x) (hbe.symm ▸ hfits _) hp hw
  rw [hae, hbe] at he
  exact ⟨hv, he, (Nat.add_le_add (Nat.add_le_add hag hbg) hg).trans_eq
    (by unfold binaryDerivativeGateBound; ring)⟩

omit [DecidableEq I] in
def binaryEnergyMean {w m : ℕ} (f : Cube I → BinaryWork (BinaryFraction w)) (z : EnergyTape I m) :
    BinaryWork (BinaryFraction w) :=
  binaryMedianOfSampledWork w (fun p => binaryProductWork (f (fun i => (p i).1)) (f (fun i => (p i).2)))
    m 1 (z, PUnit.unit)

def binaryEnergyMeanGateBound (w m G : ℕ) : ℕ :=
  binaryMedianSampledWorkGateBound w m 1 (2 * G + registerOperationGateBound w)

omit [DecidableEq I] in
theorem binaryEnergyMean_spec {w m p G : ℕ} (f : Cube I → BinaryWork (BinaryFraction w))
    (f₀ : Cube I → ℚ) (hf : ∀ x, (f x).value.Valid ∧ (f x).value.interpret = f₀ x ∧ (f x).gates ≤ G)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
    (hc : ∀ x, ClearsDenominator D (f₀ x)) (hmag : ∀ x, |f₀ x| ≤ 1)
    (z : EnergyTape I m) (hm : 0 < m) (hw : 2 * p + unsignedBits m + 1 ≤ w) :
    (binaryEnergyMean f z).value.Valid ∧
      (binaryEnergyMean f z).value.interpret = rationalSampleMean (rationalEnergyObservation f₀) m z ∧
      (binaryEnergyMean f z).gates ≤ binaryEnergyMeanGateBound w m G := by
  let φ := rationalEnergyObservation f₀
  let draw (q : I → Bool × Bool) := binaryProductWork (f (fun i => (q i).1)) (f (fun i => (q i).2))
  have hDD : D * D ≤ (2 : ℤ) ^ (2 * p) := by
    rw [show 2 * p = p + p by omega, pow_add]
    exact mul_le_mul hcap hcap hD.le (by positivity)
  have hdc (q : I → Bool × Bool) : ClearsDenominator (D * D) (φ q) := (hc _).mul (hc _)
  have hdm (q : I → Bool × Bool) : |φ q| ≤ (2 : ℚ) ^ (0 : ℕ) := by
    unfold φ rationalEnergyObservation
    rw [pow_zero, abs_mul, ← one_mul (1 : ℚ)]
    exact mul_le_mul (hmag _) (hmag _) (abs_nonneg _) (by decide)
  have hdraw (q : I → Bool × Bool) :
      (draw q).value.Valid ∧ (draw q).value.interpret = φ q ∧
        (draw q).gates ≤ 2 * G + registerOperationGateBound w := by
    obtain ⟨ha, hae, hag⟩ := hf (fun i => (q i).1)
    obtain ⟨hb, hbe, hbg⟩ := hf (fun i => (q i).2)
    have hp' : RationalWordFits w ((f (fun i => (q i).1)).value.interpret * (f (fun i => (q i).2)).value.interpret) := by
      rw [hae, hbe]
      exact (rationalEncodingBound_of_common_den (mul_pos hD hD) hDD (hdc q) (hdm q)).wordFits_of_le
        (by omega) (by omega)
    obtain ⟨hv, he, hg⟩ := binaryProductWork_spec _ _ ha hb hp'
    rw [hae, hbe] at he
    exact ⟨hv, he, hg.trans ((Nat.add_le_add_right (Nat.add_le_add hag hbg) _).trans_eq (by omega))⟩
  obtain ⟨hv, he, hg⟩ := binaryMedianOfSampledWork_spec w draw φ
    (fun q => (hdraw q).1) (fun q => (hdraw q).2.1) hm 1 (z, PUnit.unit)
    (mul_pos hD hD) hDD hdc hdm (by omega) _ (fun q => (hdraw q).2.2)
  have hs : rationalMedianOfMeans φ m 1 (z, PUnit.unit) = rationalSampleMean φ m z := by
    simp [rationalMedianOfMeans, sampleValues, median]
  exact ⟨hv, he.trans hs, hg⟩

def binaryVertexEstimate {w m : ℕ} (f : Cube I → BinaryWork (BinaryFraction w)) (z : EnergyTape I m)
    (i : I) : BinaryWork (BinaryFraction w) :=
  binaryEnergyMean (binaryQueryDerivative i f) z

def binaryPairEstimate {w m : ℕ} (f : Cube I → BinaryWork (BinaryFraction w)) (z : EnergyTape I m)
    (i j : I) : BinaryWork (BinaryFraction w) :=
  binaryEnergyMean (binaryQueryDerivative i (binaryQueryDerivative j f)) z

def binaryGraphEnergyWidth (m p : ℕ) : ℕ :=
  fractionWidth (fractionWidth (p + 3)) + (2 * (p + 2) + unsignedBits m + 1)

theorem binaryGraphEnergyEstimates_spec {w m p G : ℕ} (f : Cube I → BinaryWork (BinaryFraction w))
    (f₀ : Cube I → ℚ) (hf : ∀ x, (f x).value.Valid ∧ (f x).value.interpret = f₀ x ∧ (f x).gates ≤ G)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
    (hc : ∀ x, ClearsDenominator D (f₀ x)) (hmag : ∀ x, |f₀ x| ≤ 1)
    (z w' : EnergyTape I m) (hm : 0 < m) (hw : binaryGraphEnergyWidth m p ≤ w) :
    (∀ i, (binaryVertexEstimate f z i).value.Valid ∧
      (binaryVertexEstimate f z i).value.interpret = rationalVertexEstimate f₀ z i ∧
      (binaryVertexEstimate f z i).gates ≤ binaryEnergyMeanGateBound w m (binaryDerivativeGateBound w G)) ∧
    (∀ i j, (binaryPairEstimate f w' i j).value.Valid ∧
      (binaryPairEstimate f w' i j).value.interpret = rationalPairEstimate f₀ w' i j ∧
      (binaryPairEstimate f w' i j).gates ≤
        binaryEnergyMeanGateBound w m (binaryDerivativeGateBound w (binaryDerivativeGateBound w G))) := by
  have hwidth : fractionWidth (fractionWidth (p + 3)) ≤ w := by unfold binaryGraphEnergyWidth at hw; omega
  have hvw : 2 * (p + 1) + unsignedBits m + 1 ≤ w := by
    unfold binaryGraphEnergyWidth at hw
    omega
  have hpw : 2 * (p + 2) + unsignedBits m + 1 ≤ w := by unfold binaryGraphEnergyWidth at hw; omega
  have hD₂ : D * 2 ≤ (2 : ℤ) ^ (p + 1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hcap (by decide)
  have hD₄ : D * 2 * 2 ≤ (2 : ℤ) ^ (p + 2) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hD₂ (by decide)
  have hbase (x : Cube I) : RationalWordFits (p + 3) (f₀ x) := by
    have enc := rationalEncodingBound_of_common_den hD hcap (hc x) (b := 0)
      (by simpa only [pow_zero] using hmag x)
    exact enc.wordFits_of_le (by omega) (by omega)
  have hc₁ (i : I) (x : Cube I) := rationalQueryDerivative_den_abs i f₀ hc hmag x
  have hs₁ (i : I) (x : Cube I) :=
    binaryQueryDerivative_spec i f f₀ hf hbase (show 2 ≤ p + 3 by omega) hwidth x
  have hfit₁ (i : I) (x : Cube I) : RationalWordFits (p + 3) (rationalQueryDerivative i f₀ x) := by
    have enc := rationalEncodingBound_of_common_den (mul_pos hD (by decide)) hD₂ (hc₁ i x).1 (b := 0)
      (by simpa only [pow_zero] using (hc₁ i x).2)
    exact enc.wordFits_of_le (by omega) (by omega)
  constructor
  · intro i
    exact binaryEnergyMean_spec _ _ (hs₁ i) (mul_pos hD (by decide)) hD₂
      (fun x => (hc₁ i x).1) (fun x => (hc₁ i x).2) z hm hvw
  · intro i j
    have hc₂ (x : Cube I) := rationalQueryDerivative_den_abs i (rationalQueryDerivative j f₀)
      (fun x => (hc₁ j x).1) (fun x => (hc₁ j x).2) x
    have hs₂ (x : Cube I) := binaryQueryDerivative_spec i (binaryQueryDerivative j f)
      (rationalQueryDerivative j f₀) (hs₁ j) (hfit₁ j) (show 2 ≤ p + 3 by omega) hwidth x
    exact binaryEnergyMean_spec _ _ hs₂ (by positivity) hD₄
      (fun x => (hc₂ x).1) (fun x => (hc₂ x).2) w' hm hpw

end LeanPapers.LowRankCuts
