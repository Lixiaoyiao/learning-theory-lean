import LeanPapers.LowRankCuts.BinarySpectralSchedules

/-! The remaining prefix confidence count in the exact spectral schedule. -/

namespace LeanPapers.LowRankCuts

def binaryPrefixConfidenceWidth (b : ℕ) : ℕ := b+(2*b)

private def prefixConfidenceKernel (W : ℕ) (j cap : BinaryWord W) :
    BinaryWork (BinaryWord (W+2+5)) :=
  let sq := binaryMul W cap W cap
  let prod := binaryMul W sq.value W j
  let arg : BinaryWord (W+2) := (false,false,prod.value)
  let tail := binarySweepConfidenceSchedule (W+2) arg
  ⟨tail.value,sq.gates+prod.gates+tail.gates⟩

private theorem prefixConfidenceKernel_spec (W : ℕ) (j cap : BinaryWord W) {J K : ℕ}
    (hj : binaryValue W j = J) (hc : binaryValue W cap = K)
    (hsq : K^2 < 2^W) (hprod : J*K^2 < 2^W) :
    let out := prefixConfidenceKernel W j cap
    binaryValue (W+2+5) out.value = realPrefixBlocks J K ∧
      out.gates = 12*W^2+5*(W+3)+(W+6)*(5*(W+6)+1) := by
  let sq := binaryMul W cap W cap
  let prod := binaryMul W sq.value W j
  let arg : BinaryWord (W+2) := (false,false,prod.value)
  let tail := binarySweepConfidenceSchedule (W+2) arg
  obtain ⟨hsv,hsg⟩ := binaryMul_spec W cap W cap
  change binaryValue W sq.value = _ at hsv
  change sq.gates = _ at hsg
  rw [hc,← pow_two,Nat.mod_eq_of_lt hsq] at hsv
  obtain ⟨hpv,hpg⟩ := binaryMul_spec W sq.value W j
  change binaryValue W prod.value = _ at hpv
  change prod.gates = _ at hpg
  rw [hj,hsv,Nat.mod_eq_of_lt hprod] at hpv
  have hArg : binaryValue (W+2) arg = J*(2*K)^2 := by
    change 0+2*(0+2*binaryValue W prod.value) = _
    rw [hpv]
    ring
  obtain ⟨hv,hg⟩ := binarySweepConfidenceSchedule_spec (W+2) arg
  change binaryValue (W+2+5) tail.value = _ at hv
  rw [hArg] at hv
  refine ⟨hv,?_⟩
  change sq.gates+prod.gates+tail.gates = _
  rw [hsg,hpg,show tail.gates = _ from hg]
  ring

/-- Two integer products and the verified bitlength circuit prepare
the actual prefix confidence count. -/
def binaryPrefixConfidenceSchedule (b : ℕ) (j cap : BinaryWord b) :
    BinaryWork (BinaryWord (binaryPrefixConfidenceWidth b+2+5)) :=
  prefixConfidenceKernel (binaryPrefixConfidenceWidth b)
    (binaryWiden b j (2*b)) (binaryWiden b cap (2*b))

def binaryPrefixConfidenceScheduleGates (b : ℕ) : ℕ :=
  let W := binaryPrefixConfidenceWidth b
  12*W^2+5*(W+3)+(W+6)*(5*(W+6)+1)

theorem binaryPrefixConfidenceSchedule_spec (b : ℕ) (j cap : BinaryWord b) :
    let W := binaryPrefixConfidenceWidth b
    let out := binaryPrefixConfidenceSchedule b j cap
    binaryValue (W+2+5) out.value = realPrefixBlocks (binaryValue b j) (binaryValue b cap) ∧
      out.gates = binaryPrefixConfidenceScheduleGates b := by
  let W := binaryPrefixConfidenceWidth b
  let X := (2:ℕ)^b
  let J := binaryValue b j
  let K := binaryValue b cap
  have hj : J < X := binaryValue_lt b j
  have hk : K < X := binaryValue_lt b cap
  have hx : 0 < X := by unfold X; positivity
  have hPow : (2:ℕ)^W = X^3 := by
    rw [show W = b*3 by unfold W binaryPrefixConfidenceWidth; omega,pow_mul]
  have hsq : K^2 < 2^W := by
    rw [hPow]
    exact (Nat.pow_lt_pow_left hk (by decide)).trans_le (Nat.pow_le_pow_right hx (by decide))
  have hprod : J*K^2 < 2^W := by
    rw [hPow,show X^3 = X*X^2 by rw [pow_succ']]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk.le _)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hj (pow_pos hx _))
  exact prefixConfidenceKernel_spec W (binaryWiden b j (2*b)) (binaryWiden b cap (2*b))
    (binaryWiden_value b j (2*b)) (binaryWiden_value b cap (2*b)) hsq hprod

end LeanPapers.LowRankCuts
