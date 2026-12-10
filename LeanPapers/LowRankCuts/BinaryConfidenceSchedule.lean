import LeanPapers.LowRankCuts.BinaryTerminalBoostSchedule

/-! Binary leading-bit counts and the confidence-block parameters of the
actual spectral learner. -/

namespace LeanPapers.LowRankCuts

/-- Scan from the high end of the unsigned input. Once a one is seen,
every remaining position increments the length in a fixed-width word. -/
def binaryWordBitLength (W : ℕ) : (n : ℕ) → BinaryWord n → BinaryWork (BinaryWord W × Bool)
  | 0, _ => ⟨(binaryZero W,false),0⟩
  | n+1, x =>
    let prev := binaryWordBitLength W n x.2
    let started := prev.value.2 || x.1
    let count := binaryAdd W prev.value.1 (binaryZero W) started
    ⟨(count.value.1,started),prev.gates+1+count.gates⟩

theorem binaryWordBitLength_spec (W n : ℕ) (x : BinaryWord n) (hfit : n < 2^W) :
    let out := binaryWordBitLength W n x
    binaryValue W out.value.1 =
      (if binaryValue n x = 0 then 0 else Nat.log 2 (binaryValue n x)+1) ∧
      (out.value.2 = true ↔ 0 < binaryValue n x) ∧
      out.gates = n*(5*W+1) := by
  induction n with
  | zero => simp [binaryWordBitLength,binaryValue]
  | succ n ih =>
    let prev := binaryWordBitLength W n x.2
    let R := binaryValue n x.2
    let V := binaryValue (n+1) x
    let started := prev.value.2 || x.1
    let counter := binaryAdd W prev.value.1 (binaryZero W) started
    obtain ⟨hLen,hLive,hGates⟩ := ih x.2 ((Nat.lt_succ_self _).trans hfit)
    change binaryValue W prev.value.1 = (if R = 0 then 0 else Nat.log 2 R+1) at hLen
    change prev.value.2 = true ↔ 0 < R at hLive
    change prev.gates = _ at hGates
    have hR : R < 2^n := binaryValue_lt n x.2
    have hLenCap : binaryValue W prev.value.1 ≤ n := by
      rw [hLen]
      by_cases h : R = 0
      · simp [h]
      · rw [if_neg h]
        exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow h hR)
    have hFlagBound : binaryBit started ≤ 1 := by cases started <;> decide
    have hCountFit : binaryValue W prev.value.1 + binaryBit started < 2^W :=
      (Nat.add_le_add hLenCap hFlagBound).trans_lt hfit
    have hAdd : binaryValue W counter.value.1 = binaryValue W prev.value.1+binaryBit started := by
      change binaryValue W (binaryAdd W prev.value.1 (binaryZero W) started).value.1 = _
      rw [binaryAdd_mod,binaryValue_zero,add_zero,Nat.mod_eq_of_lt hCountFit]
    have hBit : V = binaryBit x.1 + 2*R := rfl
    have hDiv : V/2 = R := by
      have hb : binaryBit x.1 < 2 := by cases x.1 <;> decide
      omega
    have hv : binaryValue W counter.value.1 = if V = 0 then 0 else Nat.log 2 V+1 := by
      rw [hAdd,hLen]
      by_cases h : R = 0
      · have hNotLive : prev.value.2 = false :=
          Bool.eq_false_of_not_eq_true (fun hb => Nat.ne_of_gt (hLive.mp hb) h)
        have hStarted : started = x.1 := by simp [started,hNotLive]
        rw [hStarted,hBit,h]
        cases hb : x.1 <;> norm_num [binaryBit,Nat.log_of_lt (b := 2)]
      · have hStarted : started = true := by
          simp [started,hLive.mpr (Nat.pos_of_ne_zero h)]
        have hV : V ≠ 0 := by omega
        have hLog : Nat.log 2 V = Nat.log 2 R+1 := by
          rw [← Nat.log_div_mul_self 2 V,hDiv,Nat.log_mul_base (by decide) h]
        simp [h,hV,hLog,hStarted,binaryBit]
    have hFlag : started = true ↔ 0 < V := by
      rw [show started = (prev.value.2 || x.1) from rfl,Bool.or_eq_true,hLive,hBit]
      cases x.1 <;> simp [binaryBit]
    change binaryValue W counter.value.1 = _ ∧ (started = true ↔ 0 < V) ∧
      prev.gates+1+counter.gates = _
    refine ⟨hv,hFlag,?_⟩
    rw [hGates,show counter.gates = _ from (binaryAdd_spec _ _ _ _).2]
    ring

private theorem confidenceMul_spec (W : ℕ) (a b : BinaryWord W) {x y : ℕ}
    (ha : binaryValue W a = x) (hb : binaryValue W b = y) (hfit : x*y < 2^W) :
    binaryValue W (binaryMul W b W a).value = x*y ∧ (binaryMul W b W a).gates = 6*W^2 := by
  obtain ⟨hv,hg⟩ := binaryMul_spec W b W a
  refine ⟨?_,hg.trans (by ring)⟩
  rw [hv,ha,hb,Nat.mod_eq_of_lt hfit]

private theorem scheduleInc_spec (W : ℕ) (x : BinaryWord W) {X : ℕ}
    (hx : binaryValue W x = X) (hfit : X+1 < 2^W) :
    binaryValue W (binaryAdd W x (binaryZero W) true).value.1 = X+1 ∧
      (binaryAdd W x (binaryZero W) true).gates = 5*W := by
  refine ⟨?_,(binaryAdd_spec _ _ _ _).2⟩
  rw [binaryAdd_mod,hx,binaryValue_zero,add_zero,binaryBit,Nat.mod_eq_of_lt hfit]

/-- A schedule argument is shifted left by three zero wires and its
bitlength is doubled by one more zero wire. -/
def binarySweepConfidenceSchedule (n : ℕ) (a : BinaryWord n) :
    BinaryWork (BinaryWord (n+5)) :=
  let z := binaryAdd (n+1) (binaryZeroExtend n a) (binaryZero (n+1)) true
  let shifted : BinaryWord (n+4) := (false,false,false,z.value.1)
  let count := binaryWordBitLength (n+4) (n+4) shifted
  ⟨(false,count.value.1),z.gates+count.gates⟩

theorem binarySweepConfidenceSchedule_spec (n : ℕ) (a : BinaryWord n) :
    let out := binarySweepConfidenceSchedule n a
    binaryValue (n+5) out.value = sweepConfidenceBlocks (binaryValue n a) ∧
      out.gates = 5*(n+1)+(n+4)*(5*(n+4)+1) := by
  let A := binaryValue n a
  let z := binaryAdd (n+1) (binaryZeroExtend n a) (binaryZero (n+1)) true
  let shifted : BinaryWord (n+4) := (false,false,false,z.value.1)
  let count := binaryWordBitLength (n+4) (n+4) shifted
  have hA : A+1 ≤ 2^n := Nat.succ_le_of_lt (binaryValue_lt n a)
  have hfit : A+1 < 2^(n+1) := hA.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  obtain ⟨hv,hg⟩ := scheduleInc_spec (n+1) (binaryZeroExtend n a) (binaryZeroExtend_value n a) hfit
  change binaryValue (n+1) z.value.1 = A+1 at hv
  change z.gates = _ at hg
  have hShift : binaryValue (n+4) shifted = 8*(A+1) := by
    change 0+2*(0+2*(0+2*binaryValue (n+1) z.value.1)) = _
    rw [hv]
    ring
  obtain ⟨hc,_,hg'⟩ := binaryWordBitLength_spec (n+4) (n+4) shifted (Nat.lt_two_pow_self)
  change binaryValue (n+4) count.value.1 = _ at hc
  rw [hShift,if_neg (by omega : 8*(A+1) ≠ 0)] at hc
  refine ⟨?_,?_⟩
  · change 0+2*binaryValue (n+4) count.value.1 = sweepConfidenceBlocks A
    rw [hc,zero_add,sweepConfidenceBlocks]
  · change z.gates+count.gates = _
    rw [hg,show count.gates = _ from hg']

def binaryBoostConfidenceWidth (n : ℕ) : ℕ := n+(n+8)

structure BinaryBoostConfidenceWords (W : ℕ) where
  weakCalls : BinaryWord W
  validationBlocks : BinaryWord (W+1)

private def boostConfidenceKernel (W : ℕ) (rounds : BinaryWord W) :
    BinaryWork (BinaryBoostConfidenceWords W) :=
  let six := binaryMul W (binaryEncode W 6) W rounds
  let calls := binaryWordBitLength W W six.value
  let next := binaryAdd W calls.value.1 (binaryZero W) true
  let total := binaryMul W six.value W next.value.1
  let blocks := binaryWordBitLength W W total.value
  ⟨⟨calls.value.1,(false,blocks.value.1)⟩,six.gates+calls.gates+next.gates+total.gates+blocks.gates⟩

set_option maxHeartbeats 550000 in
private theorem boostConfidenceKernel_spec (W : ℕ) (rounds : BinaryWord W) {M : ℕ}
    (hM : binaryValue W rounds = M) (hPos : 0 < M) (hSix : 6 < 2^W)
    (h1 : 6*M < 2^W) (h2 : Nat.log 2 (6*M)+2 < 2^W)
    (h3 : 6*M*(Nat.log 2 (6*M)+2) < 2^W) :
    let out := boostConfidenceKernel W rounds
    let A := Nat.log 2 (6*M)+1
    binaryValue W out.value.weakCalls = A ∧
      binaryValue (W+1) out.value.validationBlocks = 2*(Nat.log 2 (6*M*(A+1))+1) ∧
      out.gates = 22*W^2+7*W := by
  let six := binaryMul W (binaryEncode W 6) W rounds
  let calls := binaryWordBitLength W W six.value
  let next := binaryAdd W calls.value.1 (binaryZero W) true
  let total := binaryMul W six.value W next.value.1
  let blocks := binaryWordBitLength W W total.value
  let A := Nat.log 2 (6*M)+1
  obtain ⟨hv,hg⟩ := confidenceMul_spec W rounds (binaryEncode W 6)
    hM (binaryEncode_value _ _ hSix) (by rwa [mul_comm])
  change binaryValue W six.value = _ at hv
  rw [mul_comm] at hv
  obtain ⟨hc,_,hcg⟩ := binaryWordBitLength_spec W W six.value Nat.lt_two_pow_self
  rw [hv,if_neg (by omega : 6*M ≠ 0)] at hc
  change binaryValue W calls.value.1 = A at hc
  obtain ⟨hj,hjg⟩ := scheduleInc_spec W calls.value.1 hc h2
  change binaryValue W next.value.1 = A+1 at hj
  obtain ⟨ht,htg⟩ := confidenceMul_spec W next.value.1 six.value hj hv (by rwa [mul_comm])
  change binaryValue W total.value = _ at ht
  rw [mul_comm] at ht
  obtain ⟨hb,_,hbg⟩ := binaryWordBitLength_spec W W total.value Nat.lt_two_pow_self
  have ht₀ : 6*M*(A+1) ≠ 0 := by positivity
  rw [ht,if_neg ht₀] at hb
  refine ⟨hc,?_,?_⟩
  · change 0+2*binaryValue W blocks.value.1 = _
    rw [show binaryValue W blocks.value.1 = _ from hb,zero_add]
  · change six.gates+calls.gates+next.gates+total.gates+blocks.gates = _
    rw [show six.gates = _ from hg,show calls.gates = _ from hcg,hjg,
      show total.gates = _ from htg,show blocks.gates = _ from hbg]
    ring

/-- Prepare the boost confidence dimensions from the actual round count.
The two bitlength scans execute without a natural-log oracle. -/
def binaryBoostConfidenceSchedule (n : ℕ) (rounds : BinaryWord n) :
    BinaryWork (BinaryBoostConfidenceWords (binaryBoostConfidenceWidth n)) :=
  boostConfidenceKernel (binaryBoostConfidenceWidth n) (binaryWiden n rounds (n+8))

theorem binaryBoostConfidenceSchedule_spec (n : ℕ) (rounds : BinaryWord n)
    (hPos : 0 < binaryValue n rounds) :
    let W := binaryBoostConfidenceWidth n
    let M := binaryValue n rounds
    let A := Nat.log 2 (6*M)+1
    let out := binaryBoostConfidenceSchedule n rounds
    binaryValue W out.value.weakCalls = A ∧
      binaryValue (W+1) out.value.validationBlocks = 2*(Nat.log 2 (6*M*(A+1))+1) ∧
      out.gates = 22*W^2+7*W := by
  let M := binaryValue n rounds
  let W := binaryBoostConfidenceWidth n
  have hM : M < 2^n := binaryValue_lt n rounds
  have h6M : 6*M < (2:ℕ)^(n+3) := by
    rw [pow_add]
    norm_num
    omega
  have hA : Nat.log 2 (6*M)+1 ≤ n+3 :=
    Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega : 6*M ≠ 0) h6M)
  have hA' : Nat.log 2 (6*M)+2 < (2:ℕ)^(n+5) := by
    have h : Nat.log 2 (6*M)+2 ≤ n+4 := by omega
    exact h.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hSum : (n+3)+(n+5) = W := by unfold W binaryBoostConfidenceWidth; omega
  have hProd : 6*M*(Nat.log 2 (6*M)+2) < (2:ℕ)^W := by
    rw [← hSum,pow_add]
    have hZ : 0 < 6*M := by omega
    exact (Nat.mul_lt_mul_of_pos_left hA' hZ).trans_le (Nat.mul_le_mul_right _ h6M.le)
  have hPow1 : (2:ℕ)^(n+3) ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  have hPow2 : (2:ℕ)^(n+5) ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  have hSix : 6 < (2:ℕ)^W := (show (6:ℕ) < 2^3 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact boostConfidenceKernel_spec W (binaryWiden n rounds (n+8)) (binaryWiden_value n rounds _)
    hPos hSix (h6M.trans_le hPow1) (hA'.trans_le hPow2) hProd

structure BinaryPreparedSpectralTail (n : ℕ) where
  counts : TerminalBoostScheduleWords (binaryTerminalBoostScheduleWidth n)
  confidence : BinaryBoostConfidenceWords (binaryBoostConfidenceWidth (binaryTerminalBoostScheduleWidth n))
  terminalBlocks : BinaryWord (n+5)

def BinaryPreparedSpectralTail.configuration {n : ℕ} (b : BinaryPreparedSpectralTail n) :
    RationalBoostParameters :=
  let W := binaryTerminalBoostScheduleWidth n
  let V := binaryBoostConfidenceWidth W
  ⟨(binaryValue W b.counts.stepNumerator:ℚ)/(binaryValue W b.counts.stepDenominator:ℚ),
    binaryValue V b.confidence.weakCalls,binaryValue W b.counts.validationSamples,
    binaryValue (V+1) b.confidence.validationBlocks⟩

/-- Prepare the complete rational boost configuration and both terminal
sample dimensions. All counts are written as binary words. -/
def binaryPrepareSpectralTail (n : ℕ) (d num den : BinaryWord n) :
    BinaryWork (BinaryPreparedSpectralTail n) :=
  let counts := binaryTerminalBoostSchedule n d num den
  let conf := binaryBoostConfidenceSchedule (binaryTerminalBoostScheduleWidth n) counts.value.rounds
  let tail := binarySweepConfidenceSchedule n d
  ⟨⟨counts.value,conf.value,tail.value⟩,counts.gates+conf.gates+tail.gates⟩

def binaryPrepareSpectralTailGates (n : ℕ) : ℕ :=
  let V := binaryBoostConfidenceWidth (binaryTerminalBoostScheduleWidth n)
  binaryTerminalBoostScheduleGates n+(22*V^2+7*V)+(5*(n+1)+(n+4)*(5*(n+4)+1))

set_option maxRecDepth 4096 in
theorem binaryPrepareSpectralTail_spec (n : ℕ) (d num den : BinaryWord n)
    (hp : 0 < binaryValue n num) (hq : 0 < binaryValue n den) :
    let W := binaryTerminalBoostScheduleWidth n
    let ε := (binaryValue n num : ℚ)/(binaryValue n den : ℚ)
    let out := binaryPrepareSpectralTail n d num den
    out.value.configuration = rationalTrainingParameters ε ∧
      binaryValue W out.value.counts.rounds = rationalTrainingRounds ε ∧
      binaryValue W out.value.counts.terminalSamples = rationalBlockSamples (rationalTerminalTolerance (binaryValue n d) ε) ∧
      binaryValue (n+5) out.value.terminalBlocks = sweepConfidenceBlocks (binaryValue n d) ∧
      out.gates = binaryPrepareSpectralTailGates n := by
  let W := binaryTerminalBoostScheduleWidth n
  let ε := (binaryValue n num : ℚ)/(binaryValue n den : ℚ)
  let counts := binaryTerminalBoostSchedule n d num den
  have hb := binaryTerminalBoostSchedule_spec n d num den hp hq
  obtain ⟨hRounds,hSamples,hTerminal,hStep,hCG⟩ := hb
  change binaryValue W counts.value.rounds = rationalTrainingRounds ε at hRounds
  have hPos : 0 < binaryValue W counts.value.rounds := by
    rw [hRounds]
    simp [rationalTrainingRounds,rationalBoostCap]
  obtain ⟨hCalls,hBlocks,hLG⟩ := binaryBoostConfidenceSchedule_spec W counts.value.rounds hPos
  obtain ⟨ht,hTG⟩ := binarySweepConfidenceSchedule_spec n d
  refine ⟨?_,hRounds,hTerminal,ht,?_⟩
  · simp only [binaryPrepareSpectralTail,BinaryPreparedSpectralTail.configuration]
    rw [hCalls,hBlocks,hRounds,hSamples,hStep]
    rfl
  · change counts.gates+(binaryBoostConfidenceSchedule W counts.value.rounds).gates+
        (binarySweepConfidenceSchedule n d).gates = _
    rw [show counts.gates = _ from hCG,show (binaryBoostConfidenceSchedule W counts.value.rounds).gates =
        _ from hLG,show (binarySweepConfidenceSchedule n d).gates = _ from hTG]
    rfl

end LeanPapers.LowRankCuts
