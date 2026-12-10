import LeanPapers.LowRankCuts.BinaryFractionKernel
import LeanPapers.LowRankCuts.RationalParameterBounds

/-! Exact bit-level preparation of the inverse-accuracy parameter and
the covariance sample count used by the rational spectral trainer. -/

namespace LeanPapers.LowRankCuts

/-- A restoring division followed by carry-in increment exactly when the
remainder is nonzero. The quotient fits the original word width. -/
def binaryCeilDiv (w : ℕ) (dividend divisor : BinaryWord w) : BinaryWork (BinaryWord w) :=
  let qr := binaryDiv w divisor w dividend
  let z := binaryZeroTest w qr.value.2
  let rounded := binaryAdd w qr.value.1 (binaryZero w) (!z.value)
  ⟨rounded.value.1,qr.gates+z.gates+1+rounded.gates⟩

def binaryCeilDivGateCount (w : ℕ) : ℕ := w*(11*(w+1)+1)+7*w+1

theorem binaryCeilDiv_spec (w : ℕ) (a d : BinaryWord w) (hd : 0 < binaryValue w d) :
    let out := binaryCeilDiv w a d
    binaryValue w out.value = ⌈(binaryValue w a : ℚ)/(binaryValue w d : ℚ)⌉₊ ∧
      out.gates = binaryCeilDivGateCount w := by
  let qr := binaryDiv w d w a
  let z := binaryZeroTest w qr.value.2
  let Q := binaryValue w qr.value.1
  let R := binaryValue w qr.value.2
  let A := binaryValue w a
  let D := binaryValue w d
  obtain ⟨hQR,hRD,hDivGates⟩ := binaryDiv_spec w d hd w a
  obtain ⟨hZero,hZGates⟩ := binaryZeroTest_spec w qr.value.2
  change A = D*Q+R at hQR
  change R < D at hRD
  change (z.value = true ↔ R = 0) at hZero
  change qr.gates = _ at hDivGates
  change z.gates = _ at hZGates
  have hDQ : Q ≤ D*Q := Nat.le_mul_of_pos_left _ hd
  have hDR : (0:ℚ) < D := by exact_mod_cast hd
  have hRatio : (A:ℚ)/(D:ℚ) = (Q:ℚ)+(R:ℚ)/(D:ℚ) := by
    rw [div_eq_iff hDR.ne',add_mul,div_mul_cancel₀ _ hDR.ne']
    have h := congrArg (fun x : ℕ => (x:ℚ)) hQR
    push_cast at h
    linarith
  have hSum : Q+binaryBit (!z.value) = ⌈(A:ℚ)/(D:ℚ)⌉₊ ∧ Q+binaryBit (!z.value) ≤ A := by
    by_cases hR : R = 0
    · have hz := hZero.mpr hR
      rw [hz]
      simp only [Bool.not_true,binaryBit,add_zero]
      rw [hRatio,hR,Nat.cast_zero,zero_div,add_zero,Nat.ceil_natCast]
      omega
    · have hz : z.value = false := Bool.eq_false_of_not_eq_true (fun h => hR (hZero.mp h))
      have hrR : (0:ℚ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
      have hRD' : (R:ℚ) < D := by exact_mod_cast hRD
      have hLo : (Q:ℚ) < (A:ℚ)/(D:ℚ) := by
        rw [hRatio]
        linarith [div_pos hrR hDR]
      have hHi : (A:ℚ)/(D:ℚ) ≤ ((Q+1:ℕ):ℚ) := by
        rw [hRatio,Nat.cast_add,Nat.cast_one]
        have hRem : (R:ℚ)/(D:ℚ) ≤ 1 := (div_le_iff₀ hDR).2 (by linarith)
        linarith
      have hlu := hLo.trans_le (Nat.le_ceil ((A:ℚ)/(D:ℚ)))
      have hln : Q < ⌈(A:ℚ)/(D:ℚ)⌉₊ := by exact_mod_cast hlu
      have hun := Nat.ceil_le.mpr hHi
      rw [hz]
      simp only [Bool.not_false,binaryBit]
      omega
  change binaryValue w (binaryAdd w qr.value.1 (binaryZero w) (!z.value)).value.1 =
      ⌈(A:ℚ)/(D:ℚ)⌉₊ ∧
    qr.gates+z.gates+1+(binaryAdd w qr.value.1 (binaryZero w) (!z.value)).gates =
      binaryCeilDivGateCount w
  constructor
  · rw [binaryAdd_mod,binaryValue_zero,add_zero]
    change (Q+binaryBit (!z.value)) % 2^w = _
    rw [Nat.mod_eq_of_lt (hSum.2.trans_lt (binaryValue_lt w a)),hSum.1]
  · rw [hDivGates,hZGates,(binaryAdd_spec _ _ _ _).2]
    unfold binaryCeilDivGateCount
    ring

/-- For ε given by positive binary numerator and denominator words, the
normal query-budget parameter is recovered exactly. -/
theorem binaryInverseAccuracy_spec (w : ℕ) (num den : BinaryWord w)
    (hnum : 0 < binaryValue w num) :
    binaryValue w (binaryCeilDiv w den num).value =
      inverseAccuracy ((binaryValue w num : ℚ)/(binaryValue w den : ℚ)) ∧
    (binaryCeilDiv w den num).gates = binaryCeilDivGateCount w := by
  rw [inverseAccuracy,inv_div]
  exact binaryCeilDiv_spec w den num hnum

theorem rationalCovarianceSamples_exact (K : ℕ) :
    rationalBlockSamples (rationalCovTolerance K) = 640000*K^4+1 := by
  by_cases hK : K = 0
  · subst K
    norm_num [rationalBlockSamples,rationalCovTolerance]
  · have hK' : (K:ℚ) ≠ 0 := by exact_mod_cast hK
    have h : 64/rationalCovTolerance K^2 = ((640000*K^4:ℕ):ℚ) := by
      unfold rationalCovTolerance
      push_cast
      field_simp [hK']
      ring
    rw [rationalBlockSamples,h,Nat.ceil_natCast]

def binaryCovarianceScheduleWidth (n : ℕ) : ℕ := n+(3*n+20)

/-- Compute the exact block sample count from the learner's width K, with
two squarings, multiplication by a fixed constant, and an increment. -/
def binaryCovarianceSchedule (n : ℕ) (k : BinaryWord n) :
    BinaryWork (BinaryWord (binaryCovarianceScheduleWidth n)) :=
  let W := binaryCovarianceScheduleWidth n
  let x := binaryWiden n k (3*n+20)
  let squared := binaryMul W x W x
  let fourth := binaryMul W squared.value W squared.value
  let scaled := binaryMul W (binaryEncode W 640000) W fourth.value
  let out := binaryAdd W scaled.value (binaryZero W) true
  ⟨out.value.1,squared.gates+fourth.gates+scaled.gates+out.gates⟩

set_option maxHeartbeats 750000 in
theorem binaryCovarianceSchedule_spec (n : ℕ) (k : BinaryWord n) :
    let W := binaryCovarianceScheduleWidth n
    let out := binaryCovarianceSchedule n k
    binaryValue W out.value = rationalBlockSamples (rationalCovTolerance (binaryValue n k)) ∧
      out.gates = 18*W^2+5*W := by
  let W := binaryCovarianceScheduleWidth n
  let K := binaryValue n k
  let x : BinaryWord W := binaryWiden n k (3*n+20)
  let squared := binaryMul W x W x
  let fourth := binaryMul W squared.value W squared.value
  let scaled := binaryMul W (binaryEncode W 640000) W fourth.value
  have hx : binaryValue W x = K := binaryWiden_value n k _
  have hK : K < 2^n := binaryValue_lt n k
  have hPow : (2:ℕ)^W = ((2:ℕ)^n)^4*1048576 := by
    rw [show W = n*4+20 by unfold W binaryCovarianceScheduleWidth; omega,pow_add,pow_mul]
    norm_num
  have hOne : 1 ≤ ((2:ℕ)^n)^4 := one_le_pow₀ (one_le_pow₀ (by decide))
  have h04 : K^4 ≤ ((2:ℕ)^n)^4 := Nat.pow_le_pow_left hK.le _
  have h02 : K^2 ≤ ((2:ℕ)^n)^4 :=
    (Nat.pow_le_pow_left hK.le _).trans (Nat.pow_le_pow_right (by positivity) (by decide))
  have hFin : 640000*K^4+1 < 2^W := by rw [hPow]; omega
  have hC : 640000 < 2^W := by rw [hPow]; omega
  have hSquare : binaryValue W squared.value = K^2 := by
    change binaryValue W (binaryMul W x W x).value = _
    rw [(binaryMul_spec _ _ _ _).1,hx,← pow_two,Nat.mod_eq_of_lt (by rw [hPow]; omega)]
  have hFourth : binaryValue W fourth.value = K^4 := by
    change binaryValue W (binaryMul W squared.value W squared.value).value = _
    rw [(binaryMul_spec _ _ _ _).1,hSquare,← pow_two,← pow_mul,
      Nat.mod_eq_of_lt (by change K^4 < _; rw [hPow]; omega)]
  have hScaled : binaryValue W scaled.value = K^4*640000 := by
    change binaryValue W (binaryMul W (binaryEncode W 640000) W fourth.value).value = _
    rw [(binaryMul_spec _ _ _ _).1,hFourth,binaryEncode_value _ _ hC]
    exact Nat.mod_eq_of_lt (by rw [mul_comm]; omega)
  change binaryValue W (binaryAdd W scaled.value (binaryZero W) true).value.1 = _ ∧
    squared.gates+fourth.gates+scaled.gates+(binaryAdd W scaled.value (binaryZero W) true).gates =
      18*W^2+5*W
  constructor
  · rw [binaryAdd_mod,hScaled,binaryValue_zero,add_zero,binaryBit,mul_comm (K^4),
      Nat.mod_eq_of_lt hFin,rationalCovarianceSamples_exact]
  · have hg1 := (binaryMul_spec W x W x).2
    have hg2 := (binaryMul_spec W squared.value W squared.value).2
    have hg3 := (binaryMul_spec W (binaryEncode W 640000) W fourth.value).2
    change squared.gates = _ at hg1
    change fourth.gates = _ at hg2
    change scaled.gates = _ at hg3
    rw [hg1,hg2,hg3,(binaryAdd_spec _ _ _ _).2]
    ring
 
end LeanPapers.LowRankCuts
