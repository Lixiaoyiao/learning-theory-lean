import LeanPapers.LowRankCuts.BinaryDNFBoostBounds
import LeanPapers.LowRankCuts.BinarySpectralSize
import LeanPapers.LowRankCuts.DNFQueryGrowth

/-! Growth of the actual DNF schedule's sizes and rational encodings. -/

namespace LeanPapers.LowRankCuts

/-- The existing dyadic complexity scale with an additive logarithm of the input
rational's bit length. This retains a polynomial dependence on that length. -/
def dnfBinaryScale (x : DNFResourceInput) : ℕ :=
  x.totalScale + unsignedBits (rationalWordBits x.edge)

theorem dnfBinaryScale_ge_one (x : DNFResourceInput) : 1 ≤ dnfBinaryScale x :=
  (total_ge_one x).trans (Nat.le_add_right _ _)

abbrev DNFNatGrowth (f : DNFResourceInput → ℕ) :=
  DNFUniformBound dnfBinaryScale (fun x => (f x : ℚ))

namespace DNFNatGrowth

variable {f g : DNFResourceInput → ℕ}

theorem ofTotal (h : DNFUniformBound DNFResourceInput.totalScale (fun x => (f x : ℚ))) :
    DNFNatGrowth f := h.transfer (fun _ => Nat.le_add_right _ _)

theorem ofRadius (h : DNFUniformBound DNFResourceInput.radiusScale (fun x => (f x : ℚ))) :
    DNFNatGrowth f := ofTotal (h.transfer DNFResourceInput.radiusScale_le_totalScale)

theorem constant (c : ℕ) : DNFNatGrowth (fun _ => c) :=
  DNFUniformBound.natural dnfBinaryScale_ge_one c

theorem ofLe (h : DNFNatGrowth g) (hle : ∀ x, f x ≤ g x) : DNFNatGrowth f :=
  DNFUniformBound.of_le h (fun _ => Nat.cast_nonneg _) (fun x => Nat.cast_le.mpr (hle x))

theorem add (hf : DNFNatGrowth f) (hg : DNFNatGrowth g) :
    DNFNatGrowth (fun x => f x + g x) := by
  simpa only [DNFNatGrowth, Nat.cast_add] using DNFUniformBound.add dnfBinaryScale_ge_one hf hg

theorem mul (hf : DNFNatGrowth f) (hg : DNFNatGrowth g) :
    DNFNatGrowth (fun x => f x * g x) := by
  simpa only [DNFNatGrowth, Nat.cast_mul] using DNFUniformBound.mul hf hg

theorem pow (hf : DNFNatGrowth f) (d : ℕ) :
    DNFNatGrowth (fun x => f x ^ d) := by
  simpa only [DNFNatGrowth, Nat.cast_pow] using DNFUniformBound.pow hf d

theorem bits (hf : DNFNatGrowth f) : DNFNatGrowth (fun x => unsignedBits (f x)) :=
  (hf.add (constant 1)).ofLe (fun x => unsignedBits_le_succ (f x))

theorem fraction (hf : DNFNatGrowth f) : DNFNatGrowth (fun x => fractionWidth (f x)) :=
  hf.add (hf.add (constant 1))

theorem dim : DNFNatGrowth (fun x => x.n) :=
  ofTotal (dnfInputSize_total.of_le (fun _ => Nat.cast_nonneg _) (fun _ => le_add_of_nonneg_right zero_le_one))

theorem index : DNFNatGrowth (fun x => x.k) := by
  refine ⟨2, fun x => ?_⟩
  have hk := (Nat.le_add_right x.k (dnfWidthInputLog x.s)).trans
    (Nat.lt_succ_sqrt' (x.k + dnfWidthInputLog x.s)).le
  have hR : Nat.sqrt (x.k + dnfWidthInputLog x.s) + 1 ≤ x.radiusScale := by
    unfold DNFResourceInput.radiusScale dnfRadiusScale
    omega
  have hle := (hk.trans (Nat.pow_le_pow_left hR 2)).trans x.radiusSquare_le_totalScale
  exact ((DyadicBound.natural x.k).weaken hle).weaken (by unfold dnfBinaryScale; omega)

end DNFNatGrowth

private theorem rationalWordBits_le_of_fits {p : ℕ} {q : ℚ} (h : RationalWordFits p q) :
    rationalWordBits q ≤ 2 * (p + 1) := by
  have hn := unsignedBits_le_of_le_pow h.1.le
  have hd := unsignedBits_le_of_le_pow h.2.le
  unfold rationalWordBits
  omega

theorem rationalQuotientWordBits_le (u v : ℚ) :
    rationalWordBits (u / v) ≤ 2 * (fractionWidth (rationalWordBits u + rationalWordBits v) + 1) :=
  rationalWordBits_le_of_fits (RationalOp.eval_wordFits .div
    ((rationalWordBits_spec u).mono (Nat.le_add_right _ _))
    ((rationalWordBits_spec v).mono (Nat.le_add_left _ _)))

private abbrev WordGrowth (f : DNFResourceInput → ℚ) :=
  DNFNatGrowth (fun x => rationalWordBits (f x))

private theorem wordConstant (c : ℚ) : WordGrowth (fun _ => c) := DNFNatGrowth.constant _

theorem dnfInputWordBits_growth : DNFNatGrowth (fun x => rationalWordBits x.edge) := by
  refine ⟨1, fun x => ⟨Nat.cast_nonneg _, ?_⟩⟩
  rw [one_mul]
  have h : rationalWordBits x.edge ≤ 2 ^ dnfBinaryScale x :=
    (unsignedBits_spec (rationalWordBits x.edge)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr h

private theorem wordNat {f : DNFResourceInput → ℕ} (hf : DNFNatGrowth f) :
    WordGrowth (fun x => (f x : ℚ)) := by
  exact ((hf.add (DNFNatGrowth.constant 1)).add (DNFNatGrowth.constant (unsignedBits 1))).ofLe
    (fun x => by
      simpa only [rationalWordBits, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast] using
        Nat.add_le_add_right (unsignedBits_le_succ (f x)) (unsignedBits 1))

private theorem wordOp (op : RationalOp) {f g : DNFResourceInput → ℚ}
    (hf : WordGrowth f) (hg : WordGrowth g) : WordGrowth (fun x => op.eval (f x) (g x)) := by
  have hw := DNFNatGrowth.mul (DNFNatGrowth.constant 2)
    ((DNFNatGrowth.fraction (DNFNatGrowth.add hf hg)).add (DNFNatGrowth.constant 1))
  exact hw.ofLe (fun x => rationalWordBits_le_of_fits (op.eval_wordFits
    ((rationalWordBits_spec (f x)).mono (Nat.le_add_right _ _))
    ((rationalWordBits_spec (g x)).mono (Nat.le_add_left _ _))))

private theorem wordAdd {f g : DNFResourceInput → ℚ} (hf : WordGrowth f) (hg : WordGrowth g) :
    WordGrowth (fun x => f x + g x) := wordOp .add hf hg

private theorem wordMul {f g : DNFResourceInput → ℚ} (hf : WordGrowth f) (hg : WordGrowth g) :
    WordGrowth (fun x => f x * g x) := wordOp .mul hf hg

private theorem wordDiv {f g : DNFResourceInput → ℚ} (hf : WordGrowth f) (hg : WordGrowth g) :
    WordGrowth (fun x => f x / g x) := wordOp .div hf hg

private theorem wordPow {f : DNFResourceInput → ℚ} {k : DNFResourceInput → ℕ}
    (hf : WordGrowth f) (hk : DNFNatGrowth k) : WordGrowth (fun x => f x ^ k x) := by
  have hw := DNFNatGrowth.mul (DNFNatGrowth.constant 2)
    ((DNFNatGrowth.mul hf hk).add (DNFNatGrowth.constant 2))
  exact hw.ofLe (fun x => by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using rationalWordBits_le_of_fits
      (rationalWordFits_pow (rationalWordBits_spec (f x)) (k x)))

private theorem markRadius_cast (s r k : ℕ) (γ : ℚ) :
    rationalDNFMarkRadius s r k γ = ((32 * (rationalDNFBagDegree s r k γ + 1) : ℕ) : ℚ) := by
  simp only [rationalDNFMarkRadius, rationalDNFCenterRate, div_div_eq_mul_div, div_one, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem dnfMarkRadiusBits_growth (r : ℕ) :
    DNFNatGrowth (fun x => rationalWordBits (rationalDNFMarkRadius x.s r x.k x.edge)) := by
  have hb : DNFNatGrowth (fun x => 32 * (rationalDNFBagDegree x.s r x.k x.edge + 1)) := by
    apply DNFNatGrowth.ofRadius
    simpa only [markRadius_cast] using dnfMarkRadius_radius r
  simpa only [markRadius_cast] using wordNat hb

theorem dnfNormBits_growth (r : ℕ) :
    DNFNatGrowth (fun x => rationalWordBits (rationalCommonDNFNorm x.s r x.k x.edge)) := by
  have hl := DNFNatGrowth.ofRadius (dnfLinearSchedule_radius r).2.2.1
  have hm : WordGrowth (fun x => rationalDNFGraphMomentBound r x.edge) :=
    wordPow (wordDiv (wordConstant 2) (wordPow dnfInputWordBits_growth (DNFNatGrowth.constant 5)))
      (DNFNatGrowth.constant (dnfGraphMomentExponent r))
  exact wordAdd (wordConstant 1) (wordMul (wordMul (wordConstant 4)
    (wordMul (wordPow (wordAdd (wordNat hl) (wordConstant 1)) (DNFNatGrowth.constant 2))
      (wordPow (dnfMarkRadiusBits_growth r) hl))) hm)

private theorem hitBits_growth :
    WordGrowth (fun x => commonDNFHit x.k x.edge) :=
  wordDiv dnfInputWordBits_growth (wordMul (wordConstant 8) (wordPow (wordConstant 2) DNFNatGrowth.index))

theorem dnfTrialScoreBits_growth (r : ℕ) :
    DNFNatGrowth (fun x => rationalWordBits (rationalCommonDNFTrialScore x.s r x.k x.edge)) :=
  wordDiv (wordPow (wordDiv hitBits_growth (dnfNormBits_growth r)) (DNFNatGrowth.constant 2)) (wordConstant 64)

theorem dnfValidationThresholdBits_growth (r : ℕ) :
    DNFNatGrowth (fun x => rationalWordBits (3 * rationalCommonDNFTrialScore x.s r x.k x.edge / 4)) :=
  wordDiv (wordMul (wordConstant 3) (dnfTrialScoreBits_growth r)) (wordConstant 4)

def dnfBinaryBoostStep (r : ℕ) (x : DNFResourceInput) : ℚ :=
  rationalCommonDNFTrialScore x.s r x.k x.edge / 8

theorem dnfBoostStepDenBits_growth (r : ℕ) :
    DNFNatGrowth (fun x => unsignedBits (dnfBinaryBoostStep r x).den) :=
  DNFNatGrowth.ofLe (wordDiv (dnfTrialScoreBits_growth r) (wordConstant 8))
    (fun _ => Nat.le_add_left _ _)

end LeanPapers.LowRankCuts




