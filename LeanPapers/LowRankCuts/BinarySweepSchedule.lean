import LeanPapers.LowRankCuts.BinaryPrefixSchedule

/-! Exact spectral sweep width and covariance schedule from unsigned binary
input words for dimension, rank and the numerator and denominator of ε. -/

namespace LeanPapers.LowRankCuts

def binarySweepScheduleWidth (n : ℕ) : ℕ := n+(4*n+18)

def binarySweepScheduleGates (n : ℕ) : ℕ :=
  let W := binarySweepScheduleWidth n
  36*W^2+binaryCeilDivGateCount W+5*W

private def binarySweepKernel (W : ℕ) (x r p q : BinaryWord W) : BinaryWork (BinaryWord W) :=
  let x2 := binaryMul W x W x
  let xr := binaryMul W r W x2.value
  let p2 := binaryMul W p W p
  let q2 := binaryMul W q W q
  let xq := binaryMul W q2.value W xr.value
  let scaled := binaryMul W (binaryEncode W 65536) W xq.value
  let ceil := binaryCeilDiv W scaled.value p2.value
  let out := binaryAdd W ceil.value (binaryZero W) true
  ⟨out.value.1,x2.gates+xr.gates+p2.gates+q2.gates+xq.gates+scaled.gates+ceil.gates+out.gates⟩

/-- Prepare the exact width for the rational sweep from ε=p/q. -/
def binarySweepSchedule (n : ℕ) (dim rank num den : BinaryWord n) :
    BinaryWork (BinaryWord (binarySweepScheduleWidth n)) :=
  let widen := fun x : BinaryWord n => binaryWiden n x (4*n+18)
  binarySweepKernel (binarySweepScheduleWidth n) (widen dim) (widen rank) (widen num) (widen den)

private theorem mul_same_exact (W : ℕ) (a b : BinaryWord W) {x y : ℕ}
    (ha : binaryValue W a = x) (hb : binaryValue W b = y) (hfit : x*y < 2^W) :
    binaryValue W (binaryMul W b W a).value = x*y ∧ (binaryMul W b W a).gates = 6*W^2 := by
  obtain ⟨hv,hg⟩ := binaryMul_spec W b W a
  refine ⟨?_,hg.trans (by ring)⟩
  rw [hv,ha,hb,Nat.mod_eq_of_lt hfit]

private theorem ceil_ratio_le_numerator (a d : ℕ) (hd : 0 < d) :
    ⌈(a:ℚ)/(d:ℚ)⌉₊ ≤ a := by
  apply Nat.ceil_le.mpr
  have hd₁ : (1:ℚ) ≤ (d:ℚ) := by exact_mod_cast hd
  apply (div_le_iff₀ (show (0:ℚ) < (d:ℚ) by linarith)).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ (Nat.cast_nonneg a : (0:ℚ) ≤ a)

set_option maxHeartbeats 600000 in
private theorem binarySweepKernel_spec (W : ℕ) (x r p q : BinaryWord W) {N R P Q : ℕ}
    (hx : binaryValue W x = N) (hr : binaryValue W r = R)
    (hp' : binaryValue W p = P) (hq' : binaryValue W q = Q)
    (hp : 0 < P) (hq : 0 < Q) (hNN : N*N < 2^W) (hPP : P*P < 2^W) (hQQ : Q*Q < 2^W)
    (hNR : N^2*R < 2^W) (hXQ : N^2*R*Q^2 < 2^W)
    (hFinal : N^2*R*Q^2*65536+1 < 2^W) (hConst : 65536 < 2^W) :
    let out := binarySweepKernel W x r p q
    binaryValue W out.value = rationalSweepWidth N R ((P:ℚ)/(Q:ℚ)) ∧
      out.gates = 36*W^2+binaryCeilDivGateCount W+5*W := by
  let x2 := binaryMul W x W x
  let xr := binaryMul W r W x2.value
  let p2 := binaryMul W p W p
  let q2 := binaryMul W q W q
  let xq := binaryMul W q2.value W xr.value
  let scaled := binaryMul W (binaryEncode W 65536) W xq.value
  let ceil := binaryCeilDiv W scaled.value p2.value
  obtain ⟨hx2,hgx2⟩ := mul_same_exact W x x hx hx hNN
  rw [← pow_two] at hx2
  change binaryValue W x2.value = N^2 at hx2
  obtain ⟨hxr,hgxr⟩ := mul_same_exact W x2.value r hx2 hr hNR
  obtain ⟨hp2,hgp2⟩ := mul_same_exact W p p hp' hp' hPP
  rw [← pow_two] at hp2
  change binaryValue W p2.value = P^2 at hp2
  obtain ⟨hq2,hgq2⟩ := mul_same_exact W q q hq' hq' hQQ
  rw [← pow_two] at hq2
  change binaryValue W q2.value = Q^2 at hq2
  obtain ⟨hxq,hgxq⟩ := mul_same_exact W xr.value q2.value hxr hq2 hXQ
  have hScaledFit : N^2*R*Q^2*65536 < 2^W := (Nat.lt_succ_self _).trans hFinal
  obtain ⟨hScaled,hgScaled⟩ := mul_same_exact W xq.value (binaryEncode W 65536)
    hxq (binaryEncode_value W 65536 hConst) hScaledFit
  change binaryValue W scaled.value = N^2*R*Q^2*65536 at hScaled
  have hp2pos : 0 < binaryValue W p2.value := by rw [hp2]; exact pow_pos hp _
  obtain ⟨hCeil,hgCeil⟩ := binaryCeilDiv_spec W scaled.value p2.value hp2pos
  rw [hScaled,hp2] at hCeil
  change binaryValue W ceil.value = _ at hCeil
  have hCeilBound := ceil_ratio_le_numerator (N^2*R*Q^2*65536) (P^2) (pow_pos hp _)
  have hCeilFit : (⌈((N^2*R*Q^2*65536:ℕ):ℚ)/((P^2:ℕ):ℚ)⌉₊ : ℕ)+1 < 2^W :=
    (Nat.add_le_add_right hCeilBound 1).trans_lt hFinal
  have hRatEq : ((N^2*R*Q^2*65536:ℕ):ℚ)/((P^2:ℕ):ℚ) =
      1024*(N:ℚ)^2*(R:ℚ)/((((P:ℚ)/(Q:ℚ))/8)^2) := by
    have hp₀ : (P:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hq₀ : (Q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp [hp₀,hq₀]
    ring
  change binaryValue W (binaryAdd W ceil.value (binaryZero W) true).value.1 =
      rationalSweepWidth N R ((P:ℚ)/(Q:ℚ)) ∧ _
  constructor
  · rw [binaryAdd_mod,hCeil,binaryValue_zero,add_zero,binaryBit,Nat.mod_eq_of_lt hCeilFit,
      hRatEq,rationalSweepWidth]
  · change x2.gates+xr.gates+p2.gates+q2.gates+xq.gates+scaled.gates+ceil.gates+
      (binaryAdd W ceil.value (binaryZero W) true).gates = 36*W^2+binaryCeilDivGateCount W+5*W
    rw [show x2.gates = _ from hgx2,show xr.gates = _ from hgxr,show p2.gates = _ from hgp2,
      show q2.gates = _ from hgq2,show xq.gates = _ from hgxq,show scaled.gates = _ from hgScaled,
      show ceil.gates = _ from hgCeil,(binaryAdd_spec _ _ _ _).2]
    ring

theorem binarySweepSchedule_spec (n : ℕ) (dim rank num den : BinaryWord n)
    (hp : 0 < binaryValue n num) (hq : 0 < binaryValue n den) :
    let W := binarySweepScheduleWidth n
    let out := binarySweepSchedule n dim rank num den
    binaryValue W out.value =
      rationalSweepWidth (binaryValue n dim) (binaryValue n rank)
        ((binaryValue n num : ℚ)/(binaryValue n den : ℚ)) ∧
    out.gates = binarySweepScheduleGates n := by
  let W := binarySweepScheduleWidth n
  let X := (2:ℕ)^n
  let N := binaryValue n dim
  let R := binaryValue n rank
  let P := binaryValue n num
  let Q := binaryValue n den
  have hN : N ≤ X := (binaryValue_lt n dim).le
  have hR : R ≤ X := (binaryValue_lt n rank).le
  have hP : P ≤ X := (binaryValue_lt n num).le
  have hQ : Q ≤ X := (binaryValue_lt n den).le
  have hX : 0 < X := by unfold X; positivity
  have hX₅ : 1 ≤ X^5 := one_le_pow₀ (Nat.succ_le_of_lt hX)
  have hPow : (2:ℕ)^W = X^5*262144 := by
    rw [show W = n*5+18 by unfold W binarySweepScheduleWidth; omega,pow_add,pow_mul]
    norm_num [X]
  have hPow2 (d : ℕ) (hd : d ≤ X) : d^2 ≤ X^2 := Nat.pow_le_pow_left hd _
  have h35 : N^2*R ≤ X^3 := by
    simpa only [pow_succ] using Nat.mul_le_mul (hPow2 N hN) hR
  have h55 : N^2*R*Q^2 ≤ X^5 := by
    simpa only [show 5 = 3+2 by decide,pow_add] using Nat.mul_le_mul h35 (hPow2 Q hQ)
  have hFit5 (z : ℕ) (hz : z ≤ X^5) : z < 2^W := by rw [hPow]; omega
  have hFit3 (z : ℕ) (hz : z ≤ X^3) : z < 2^W :=
    hFit5 _ (hz.trans (Nat.pow_le_pow_right hX (by decide)))
  have hFit2 (z : ℕ) (hz : z ≤ X^2) : z < 2^W :=
    hFit5 _ (hz.trans (Nat.pow_le_pow_right hX (by decide)))
  have hFinal : N^2*R*Q^2*65536+1 < 2^W := by
    rw [hPow]
    omega
  have hConst : 65536 < 2^W := by rw [hPow]; omega
  have mulFit2 (d : ℕ) (hd : d ≤ X) : d*d < 2^W := by
    rw [← pow_two]
    exact hFit2 _ (hPow2 d hd)
  exact binarySweepKernel_spec W
    (binaryWiden n dim (4*n+18)) (binaryWiden n rank (4*n+18))
    (binaryWiden n num (4*n+18)) (binaryWiden n den (4*n+18))
    (binaryWiden_value n dim _) (binaryWiden_value n rank _)
    (binaryWiden_value n num _) (binaryWiden_value n den _)
    hp hq (mulFit2 N hN) (mulFit2 P hP) (mulFit2 Q hQ)
    (hFit3 _ h35) (hFit5 _ h55) hFinal hConst


structure BinaryPreparedSpectralPrefix (n : ℕ) where
  inverseAccuracyWord : BinaryWord n
  sweepWidthWord : BinaryWord (binarySweepScheduleWidth n)
  covarianceSamplesWord : BinaryWord (binaryCovarianceScheduleWidth (binarySweepScheduleWidth n))

/-- Prepare the three data fields used by the spectral prefix schedule
from the same exact rational input words. -/
def binaryPrepareSpectralPrefix (n : ℕ) (dim rank num den : BinaryWord n) :
    BinaryWork (BinaryPreparedSpectralPrefix n) :=
  let inv := binaryCeilDiv n den num
  let sweep := binarySweepSchedule n dim rank num den
  let cov := binaryCovarianceSchedule (binarySweepScheduleWidth n) sweep.value
  ⟨⟨inv.value,sweep.value,cov.value⟩,inv.gates+sweep.gates+cov.gates⟩

def binaryPrepareSpectralPrefixGates (n : ℕ) : ℕ :=
  let W := binaryCovarianceScheduleWidth (binarySweepScheduleWidth n)
  binaryCeilDivGateCount n+binarySweepScheduleGates n+18*W^2+5*W

set_option maxRecDepth 4096 in
theorem binaryPrepareSpectralPrefix_spec (n : ℕ) (dim rank num den : BinaryWord n)
    (hp : 0 < binaryValue n num) (hq : 0 < binaryValue n den) :
    let ε := (binaryValue n num : ℚ)/(binaryValue n den : ℚ)
    let K := rationalSweepWidth (binaryValue n dim) (binaryValue n rank) ε
    let out := binaryPrepareSpectralPrefix n dim rank num den
    binaryValue n out.value.inverseAccuracyWord = inverseAccuracy ε ∧
      binaryValue (binarySweepScheduleWidth n) out.value.sweepWidthWord = K ∧
      binaryValue (binaryCovarianceScheduleWidth (binarySweepScheduleWidth n)) out.value.covarianceSamplesWord =
        rationalBlockSamples (rationalCovTolerance K) ∧
      out.gates = binaryPrepareSpectralPrefixGates n := by
  let W := binarySweepScheduleWidth n
  obtain ⟨hInv,hInvG⟩ := binaryInverseAccuracy_spec n num den hp
  obtain ⟨hSweep,hSweepG⟩ := binarySweepSchedule_spec n dim rank num den hp hq
  obtain ⟨hCov,hCovG⟩ := binaryCovarianceSchedule_spec W (binarySweepSchedule n dim rank num den).value
  simp only [binaryPrepareSpectralPrefix,binaryPrepareSpectralPrefixGates]
  refine ⟨hInv,hSweep,hCov.trans (congrArg (fun k => rationalBlockSamples (rationalCovTolerance k)) hSweep),?_⟩
  rw [hInvG,hSweepG,show (binaryCovarianceSchedule W (binarySweepSchedule n dim rank num den).value).gates =
      18*(binaryCovarianceScheduleWidth W)^2+5*binaryCovarianceScheduleWidth W from hCovG]
  ring

end LeanPapers.LowRankCuts
