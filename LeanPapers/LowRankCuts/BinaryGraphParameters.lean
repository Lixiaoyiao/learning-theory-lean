import LeanPapers.LowRankCuts.BinaryObservedGraph
import LeanPapers.LowRankCuts.BinarySpectralSize

/-! A linear-width power bound keeps the DNF graph thresholds exact. -/

namespace LeanPapers.LowRankCuts

theorem rationalWordFits_pow {p : ℕ} {x : ℚ} (hx : RationalWordFits p x) (k : ℕ) :
    RationalWordFits (p * k + 1) (x ^ k) := by
  obtain ⟨hn, hd⟩ := hx
  have hlt : (2 : ℕ) ^ (p * k) < 2 ^ (p * k + 1) := by
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ (p * k) := by positivity
    omega
  simp only [RationalWordFits, Rat.num_pow, Rat.den_pow, Int.natAbs_pow]
  rw [pow_mul] at hlt
  exact ⟨(Nat.pow_le_pow_left hn.le k).trans_lt hlt, (Nat.pow_le_pow_left hd.le k).trans_lt hlt⟩

private theorem rationalNatural_wordFits (x : ℕ) : RationalWordFits (unsignedBits x) (x : ℚ) := by
  have h := unsignedBits_spec x
  have hpos : (1 : ℕ) < 2 ^ unsignedBits x := one_lt_pow₀ (by decide) (by unfold unsignedBits; omega)
  simpa only [RationalWordFits, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast] using And.intro h hpos

private abbrev paramOpBits (p q : ℕ) := fractionWidth (p + q)

private theorem paramOpFits (op : RationalOp) {p q : ℕ} {x y : ℚ}
    (hx : RationalWordFits p x) (hy : RationalWordFits q y) :
    RationalWordFits (paramOpBits p q) (op.eval x y) :=
  op.eval_wordFits (hx.mono (Nat.le_add_right _ _)) (hy.mono (Nat.le_add_left _ _))

def rationalDNFNoiseBits (D : ℕ) : ℕ :=
  paramOpBits 2 (paramOpBits 2 (unsignedBits (8 * (D + 1))))

theorem rationalDNFGraphNoise_wordFits (D : ℕ) :
    RationalWordFits (rationalDNFNoiseBits D) (rationalDNFGraphNoise D) := by
  have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  have hdiv := paramOpFits .div h₁ (rationalNatural_wordFits (8 * (D + 1)))
  have h := paramOpFits .sub h₁ hdiv
  simpa only [RationalOp.eval, rationalDNFGraphNoise, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat] using h

def rationalDNFMomentBits (r p : ℕ) : ℕ :=
  paramOpBits 2 (p * 5 + 1) * dnfGraphMomentExponent r + 1

theorem rationalDNFGraphMomentBound_wordFits (r : ℕ) {p : ℕ} {γ : ℚ} (hγ : RationalWordFits p γ) :
    RationalWordFits (rationalDNFMomentBits r p) (rationalDNFGraphMomentBound r γ) := by
  have h₂ : RationalWordFits 2 (2 : ℚ) := by unfold RationalWordFits; decide
  exact rationalWordFits_pow (paramOpFits .div h₂ (rationalWordFits_pow hγ 5)) (dnfGraphMomentExponent r)

def rationalDNFTargetBits (r p D : ℕ) : ℕ :=
  paramOpBits (paramOpBits p (paramOpBits 7 (rationalDNFMomentBits r p)) * 2 + 1)
    (rationalDNFNoiseBits D * (2 * D) + 1)

theorem rationalDNFGraphTarget_wordFits (r D : ℕ) {p : ℕ} {γ : ℚ} (hγ : RationalWordFits p γ) :
    RationalWordFits (rationalDNFTargetBits r p D)
      (rationalDNFGraphTarget γ (rationalDNFGraphMomentBound r γ) (rationalDNFGraphNoise D) D) := by
  have hc : RationalWordFits 7 (64 : ℚ) := by unfold RationalWordFits; decide
  have hB := rationalDNFGraphMomentBound_wordFits r hγ
  have hα := rationalDNFGraphNoise_wordFits D
  have hα' : RationalWordFits (rationalDNFNoiseBits D * (2 * D) + 1) ((rationalDNFGraphNoise D ^ 2) ^ D) := by
    rw [← pow_mul]
    exact rationalWordFits_pow hα _
  exact paramOpFits .mul (rationalWordFits_pow (paramOpFits .div hγ (paramOpFits .mul hc hB)) 2) hα'

def rationalDNFPrecisionBits (n r p D : ℕ) : ℕ :=
  paramOpBits (rationalDNFTargetBits r p D) (unsignedBits (8 * (n ^ 2 + 1)))

def rationalDNFThresholdBits (r p D d : ℕ) : ℕ :=
  paramOpBits (paramOpBits (rationalDNFTargetBits r p D) (paramOpBits 2 (rationalDNFNoiseBits D)))
    (unsignedBits (4 * (d + 1))) + 2

theorem rationalDNFGraphPrecision_wordFits (n r D : ℕ) {p : ℕ} {γ : ℚ} (hγ : RationalWordFits p γ) :
    RationalWordFits (rationalDNFPrecisionBits n r p D)
      (rationalDNFGraphPrecision γ (rationalDNFGraphMomentBound r γ) (rationalDNFGraphNoise D) D n) := by
  have h := paramOpFits .div (rationalDNFGraphTarget_wordFits r D hγ) (rationalNatural_wordFits (8 * (n ^ 2 + 1)))
  simpa only [RationalOp.eval, rationalDNFGraphPrecision, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat] using h

theorem rationalDNFGraphThreshold_wordFits (r D d : ℕ) {p : ℕ} {γ : ℚ} (hγ : RationalWordFits p γ) :
    RationalWordFits (rationalDNFThresholdBits r p D d)
      (rationalDNFGraphThreshold γ (rationalDNFGraphMomentBound r γ) (rationalDNFGraphNoise D) D d) := by
  have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  have h := paramOpFits .div (paramOpFits .mul (rationalDNFGraphTarget_wordFits r D hγ)
    (paramOpFits .sub h₁ (rationalDNFGraphNoise_wordFits D))) (rationalNatural_wordFits (4 * (d + 1)))
  have hc : (4 * (d + 1) : ℕ) = 4 * (d + 1) := rfl
  unfold rationalDNFGraphThreshold
  rcases min_choice (1 : ℚ) (_ / _) with he | he
  · rw [he]
    exact h₁.mono (Nat.le_add_left _ _)
  · rw [he]
    have hp : paramOpBits (paramOpBits (rationalDNFTargetBits r p D) (paramOpBits 2 (rationalDNFNoiseBits D)))
        (unsignedBits (4 * (d + 1))) ≤ rationalDNFThresholdBits r p D d := Nat.le_add_right _ _
    simpa only [RationalOp.eval, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h.mono hp

def rationalCommonDNFGraphParamBits (n s r k : ℕ) (γ : ℚ) (p : ℕ) : ℕ :=
  let D := rationalDNFDegree s r k γ
  let d := r * rationalDNFWidth s r γ
  rationalDNFPrecisionBits n r p D + rationalDNFThresholdBits r p D d

theorem rationalCommonDNFGraphParams_wordFits (n s r k : ℕ) {p : ℕ} {γ : ℚ} (hγ : RationalWordFits p γ) :
    RationalWordFits (rationalCommonDNFGraphParamBits n s r k γ p) (rationalCommonDNFPrecision n s r k γ) ∧
      RationalWordFits (rationalCommonDNFGraphParamBits n s r k γ p) (rationalCommonDNFThreshold s r k γ) :=
  ⟨(rationalDNFGraphPrecision_wordFits n r (rationalDNFDegree s r k γ) hγ).mono (Nat.le_add_right _ _),
    (rationalDNFGraphThreshold_wordFits r (rationalDNFDegree s r k γ) (r * rationalDNFWidth s r γ) hγ).mono
      (Nat.le_add_left _ _)⟩

def binaryCommonDNFGraphWidth (n s r k : ℕ) (γ : ℚ) (p q : ℕ) : ℕ :=
  binaryClosedBagsWidth (rationalCommonDNFGraphSamples n s r k γ) p (rationalCommonDNFGraphParamBits n s r k γ q)

theorem binaryCalibratedDNFBags_spec (n s r k : ℕ) {γ : ℚ} {p q G : ℕ}
    (f : Cube (Fin n) → BinaryWork (BinaryFraction (binaryCommonDNFGraphWidth n s r k γ p q)))
    (f₀ : Cube (Fin n) → ℚ) (hf : ∀ x, (f x).value.Valid ∧ (f x).value.interpret = f₀ x ∧ (f x).gates ≤ G)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f₀ x)) (hmag : ∀ x, |f₀ x| ≤ 1)
    (z : RationalCommonDNFGraphTape n s r k γ) (hγ : RationalWordFits q γ) :
    let out := binaryCommonDNFBags n s r k γ p (rationalCommonDNFGraphParamBits n s r k γ q) f z
    out.value = rationalCommonDNFBags n s r k γ f₀ z ∧
      out.gates ≤ binaryClosedBagsGateBound
        n (binaryCommonDNFGraphWidth n s r k γ p q) (rationalCommonDNFGraphSamples n s r k γ) G := by
  have hm : 0 < rationalCommonDNFGraphSamples n s r k γ := by unfold rationalCommonDNFGraphSamples; omega
  obtain ⟨hη, hτ⟩ := rationalCommonDNFGraphParams_wordFits n s r k hγ
  exact binaryCommonDNFBags_spec n s r k γ f f₀ hf hD hcap hclear hmag z hm hη hτ

end LeanPapers.LowRankCuts
