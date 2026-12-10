import LeanPapers.LowRankCuts.BinaryDNFFairDrawCount

/-! Exact binary generation of the integer fair-DNF schedule from two positive ratios. -/

namespace LeanPapers.LowRankCuts

/-- The two rational schedule inputs are represented by unsigned numerator
and denominator words. The representations need not be reduced. -/
structure BinaryDNFDrawRatios (b : ℕ) where
  dimension : BinaryWord b
  precisionNumerator : BinaryWord b
  precisionDenominator : BinaryWord b
  hitNumerator : BinaryWord b
  hitDenominator : BinaryWord b

def binaryDNFDrawScheduleWidth (b : ℕ) : ℕ := b+(3*b+24)

private def drawMul (w : ℕ) (x y : BinaryWord w) : BinaryWork (BinaryWord w) :=
  binaryMul w y w x

private theorem drawMul_spec (w : ℕ) (x y : BinaryWord w) {X Y : ℕ}
    (hx : binaryValue w x = X) (hy : binaryValue w y = Y) (hfit : X*Y < 2^w) :
    binaryValue w (drawMul w x y).value = X*Y ∧ (drawMul w x y).gates = 6*w^2 := by
  unfold drawMul
  obtain ⟨hv,hg⟩ := binaryMul_spec w y w x
  rw [hx,hy,Nat.mod_eq_of_lt hfit] at hv
  exact ⟨hv,hg.trans (by ring)⟩

private def drawInc (w : ℕ) (x : BinaryWord w) : BinaryWork (BinaryWord w) :=
  let s := binaryAdd w x (binaryZero w) true
  ⟨s.value.1,s.gates⟩

private theorem drawInc_spec (w : ℕ) (x : BinaryWord w) {X : ℕ}
    (hx : binaryValue w x = X) (hfit : X+1 < 2^w) :
    binaryValue w (drawInc w x).value = X+1 ∧ (drawInc w x).gates = 5*w := by
  unfold drawInc
  constructor
  · rw [binaryAdd_mod,binaryValue_zero,hx,add_zero,binaryBit,Nat.mod_eq_of_lt hfit]
  · exact (binaryAdd_spec _ _ _ _).2

private def drawCeilPlusOne (w : ℕ) (n d : BinaryWord w) : BinaryWork (BinaryWord w) :=
  let q := binaryCeilDiv w n d
  let x := drawInc w q.value
  ⟨x.value,q.gates+x.gates⟩

private theorem ceilRatio_le_num (N D : ℕ) (hD : 0 < D) : ⌈(N:ℚ)/(D:ℚ)⌉₊ ≤ N := by
  apply Nat.ceil_le.mpr
  have h : (1:ℚ) ≤ (D:ℚ) := by exact_mod_cast hD
  apply (div_le_iff₀ (show (0:ℚ) < (D:ℚ) by linarith)).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N : (0:ℚ) ≤ N)

private theorem drawCeilPlusOne_spec (w : ℕ) (n d : BinaryWord w) {N D : ℕ}
    (hn : binaryValue w n = N) (hd : binaryValue w d = D) (hD : 0 < D) (hfit : N+1 < 2^w) :
    binaryValue w (drawCeilPlusOne w n d).value = ⌈(N:ℚ)/(D:ℚ)⌉₊+1 ∧
      (drawCeilPlusOne w n d).gates = binaryCeilDivGateCount w+5*w := by
  let q := binaryCeilDiv w n d
  obtain ⟨hq,hg⟩ := binaryCeilDiv_spec w n d (hd.symm ▸ hD)
  change binaryValue w q.value = _ at hq
  rw [hn,hd] at hq
  obtain ⟨hx,hxg⟩ := drawInc_spec w q.value hq
    ((Nat.add_le_add_right (ceilRatio_le_num N D hD) 1).trans_lt hfit)
  refine ⟨hx,?_⟩
  change q.gates+(drawInc w q.value).gates = _
  rw [show q.gates = _ from hg,hxg]

private def drawScheduleKernel (w : ℕ) (d p q a b : BinaryWord w) :
    BinaryWork (BinaryDNFDrawParameters w) :=
  let next := drawInc w d
  let board := drawMul w d next.value
  let pp := drawMul w p p
  let qq := drawMul w q q
  let graphBase := drawMul w board.value qq.value
  let graphNum := drawMul w graphBase.value (binaryEncode w 4)
  let graph := drawCeilPlusOne w graphNum.value pp.value
  let trialNum := drawMul w b (binaryEncode w 56)
  let trialDen := drawMul w a (binaryEncode w 15)
  let trials := drawCeilPlusOne w trialNum.value trialDen.value
  let a2 := drawMul w a a
  let b2 := drawMul w b b
  let a4 := drawMul w a2.value a2.value
  let b4 := drawMul w b2.value b2.value
  let boostNum := drawMul w b4.value (binaryEncode w (2^20))
  let rounds := drawCeilPlusOne w boostNum.value a4.value
  let six := drawMul w rounds.value (binaryEncode w 6)
  let calls := binaryWordBitLength w w six.value
  ⟨⟨d,graph.value,trials.value,calls.value.1,rounds.value⟩,
    next.gates+board.gates+pp.gates+qq.gates+graphBase.gates+graphNum.gates+graph.gates+
      trialNum.gates+trialDen.gates+trials.gates+a2.gates+b2.gates+a4.gates+b4.gates+boostNum.gates+
      rounds.gates+six.gates+calls.gates⟩

def binaryDNFDrawScheduleGateCount (w : ℕ) : ℕ :=
  78*w^2+3*binaryCeilDivGateCount w+20*w+w*(5*w+1)

/-- Execute the two graph/trial ceilings and the boost ceiling in binary.
The weak-call counter is a leading-bit scan, with no logarithm oracle. -/
def binaryDNFDrawSchedule {b : ℕ} (p : BinaryDNFDrawRatios b) :
    BinaryWork (BinaryDNFDrawParameters (binaryDNFDrawScheduleWidth b)) :=
  let lift (x : BinaryWord b) := binaryWiden b x (3*b+24)
  drawScheduleKernel (binaryDNFDrawScheduleWidth b) (lift p.dimension)
    (lift p.precisionNumerator) (lift p.precisionDenominator) (lift p.hitNumerator) (lift p.hitDenominator)

set_option maxHeartbeats 900000 in
private theorem drawScheduleKernel_spec (w : ℕ) (d p q a b : BinaryWord w) {D P Q A B X : ℕ}
    (hd : binaryValue w d = D) (hp : binaryValue w p = P) (hq : binaryValue w q = Q)
    (ha : binaryValue w a = A) (hb : binaryValue w b = B) (hP : 0 < P) (hA : 0 < A)
    (hD : D+1 ≤ X) (hPX : P ≤ X) (hQX : Q ≤ X) (hAX : A ≤ X) (hBX : B ≤ X)
    (hW : X^4*2^24 = 2^w) :
    let M := ⌈((B^4*2^20:ℕ):ℚ)/((A^4:ℕ):ℚ)⌉₊+1
    let out := drawScheduleKernel w d p q a b
    binaryValue w out.value.dimension = D ∧
      binaryValue w out.value.graphSamples = ⌈((D*(D+1)*Q^2*4:ℕ):ℚ)/((P^2:ℕ):ℚ)⌉₊+1 ∧
      binaryValue w out.value.trials = ⌈((B*56:ℕ):ℚ)/((A*15:ℕ):ℚ)⌉₊+1 ∧
      binaryValue w out.value.weakCalls = Nat.log 2 (6*M)+1 ∧
      binaryValue w out.value.boostRounds = M ∧
      out.gates = binaryDNFDrawScheduleGateCount w := by
  let next := drawInc w d
  let board := drawMul w d next.value
  let pp := drawMul w p p
  let qq := drawMul w q q
  let graphBase := drawMul w board.value qq.value
  let graphNum := drawMul w graphBase.value (binaryEncode w 4)
  let graph := drawCeilPlusOne w graphNum.value pp.value
  let trialNum := drawMul w b (binaryEncode w 56)
  let trialDen := drawMul w a (binaryEncode w 15)
  let trials := drawCeilPlusOne w trialNum.value trialDen.value
  let a2 := drawMul w a a
  let b2 := drawMul w b b
  let a4 := drawMul w a2.value a2.value
  let b4 := drawMul w b2.value b2.value
  let boostNum := drawMul w b4.value (binaryEncode w (2^20))
  let rounds := drawCeilPlusOne w boostNum.value a4.value
  let six := drawMul w rounds.value (binaryEncode w 6)
  let calls := binaryWordBitLength w w six.value
  let M := ⌈((B^4*2^20:ℕ):ℚ)/((A^4:ℕ):ℚ)⌉₊+1
  have hX : 0 < X := by omega
  have hOne : 1 ≤ X^4 := one_le_pow₀ (Nat.succ_le_of_lt hX)
  have hBound : X^4*16777216 = 2^w := by simpa only [Nat.reducePow] using hW
  have fit {z c : ℕ} (hz : z ≤ X^4) (hc : c ≤ 1048576) : z*c+1 < 2^w := by
    have h := Nat.mul_le_mul hz hc
    omega
  have plain {z : ℕ} (hz : z ≤ X^4) : z < 2^w := by
    have h := fit hz (by decide : (1:ℕ) ≤ 1048576)
    rw [Nat.mul_one] at h
    exact (Nat.lt_succ_self _).trans h
  have const {c : ℕ} (hc : c ≤ 1048576) : c < 2^w := by
    have h := fit hOne hc
    rw [Nat.one_mul] at h
    exact (Nat.lt_succ_self _).trans h
  have hPow (z : ℕ) (hz : z ≤ X) (k : ℕ) (hk : k ≤ 4) : z^k ≤ X^4 :=
    (Nat.pow_le_pow_left hz _).trans (Nat.pow_le_pow_right hX hk)
  have hBoard : D*(D+1) ≤ X^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) hD
  have hGraph : D*(D+1)*Q^2 ≤ X^4 := by
    rw [show 4 = 2+2 by decide,pow_add]
    exact Nat.mul_le_mul hBoard (Nat.pow_le_pow_left hQX _)
  obtain ⟨hNext,hNextG⟩ := drawInc_spec w d hd (plain (hD.trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right hX (show 1 ≤ 4 by decide))))
  obtain ⟨hBoardV,hBoardG⟩ := drawMul_spec w d next.value hd hNext
    (plain (hBoard.trans (Nat.pow_le_pow_right hX (by decide))))
  have square {y : BinaryWord w} {Y : ℕ} (hy : binaryValue w y = Y) (hf : Y^2 ≤ X^4) :
      binaryValue w (drawMul w y y).value = Y^2 ∧ (drawMul w y y).gates = 6*w^2 := by
    simpa only [pow_two] using drawMul_spec w y y hy hy (plain (by simpa only [pow_two] using hf))
  obtain ⟨hPP,hPPG⟩ := square hp (hPow P hPX 2 (by decide))
  obtain ⟨hQQ,hQQG⟩ := square hq (hPow Q hQX 2 (by decide))
  obtain ⟨hGraphBase,hGraphBaseG⟩ := drawMul_spec w board.value qq.value hBoardV hQQ (plain hGraph)
  obtain ⟨hGraphNum,hGraphNumG⟩ := drawMul_spec w graphBase.value (binaryEncode w 4) hGraphBase
    (binaryEncode_value _ _ (const (by decide))) ((Nat.lt_succ_self _).trans (fit hGraph (by decide)))
  obtain ⟨hGraphCount,hGraphCountG⟩ := drawCeilPlusOne_spec w graphNum.value pp.value hGraphNum hPP
    (pow_pos hP _) (fit hGraph (by decide))
  have hFour (z : ℕ) (hz : z ≤ X) : z ≤ X^4 := by simpa only [pow_one] using hPow z hz 1 (by decide)
  obtain ⟨hTrialNum,hTrialNumG⟩ := drawMul_spec w b (binaryEncode w 56) hb
    (binaryEncode_value _ _ (const (by decide))) ((Nat.lt_succ_self _).trans (fit (hFour B hBX) (by decide)))
  obtain ⟨hTrialDen,hTrialDenG⟩ := drawMul_spec w a (binaryEncode w 15) ha
    (binaryEncode_value _ _ (const (by decide))) ((Nat.lt_succ_self _).trans (fit (hFour A hAX) (by decide)))
  obtain ⟨hTrials,hTrialsG⟩ := drawCeilPlusOne_spec w trialNum.value trialDen.value hTrialNum hTrialDen
    (by positivity) (fit (hFour B hBX) (by decide))
  obtain ⟨hA2,hA2G⟩ := square ha (hPow A hAX 2 (by decide))
  obtain ⟨hB2,hB2G⟩ := square hb (hPow B hBX 2 (by decide))
  have hA4fit : (A^2)^2 ≤ X^4 := by rw [← pow_mul]; exact Nat.pow_le_pow_left hAX _
  have hB4fit : (B^2)^2 ≤ X^4 := by rw [← pow_mul]; exact Nat.pow_le_pow_left hBX _
  obtain ⟨hA4,hA4G⟩ := square hA2 hA4fit
  obtain ⟨hB4,hB4G⟩ := square hB2 hB4fit
  rw [← pow_mul] at hA4 hB4
  obtain ⟨hBoostNum,hBoostNumG⟩ := drawMul_spec w b4.value (binaryEncode w (2^20)) hB4
    (binaryEncode_value _ _ (const (by decide)))
    ((Nat.lt_succ_self _).trans (fit (Nat.pow_le_pow_left hBX 4) (by decide)))
  obtain ⟨hRounds,hRoundsG⟩ := drawCeilPlusOne_spec w boostNum.value a4.value hBoostNum hA4
    (pow_pos hA _) (fit (Nat.pow_le_pow_left hBX 4) (by decide))
  have hPos : 0 < M := Nat.succ_pos _
  have hM : M ≤ B^4*2^20+1 := Nat.add_le_add_right (ceilRatio_le_num _ _ (pow_pos hA _)) _
  have hSixFit : M*6 < 2^w := by
    have h := Nat.mul_le_mul_right 6 (hM.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (2^20)
      (Nat.pow_le_pow_left hBX 4)) 1))
    norm_num at h
    omega
  obtain ⟨hSix,hSixG⟩ := drawMul_spec w rounds.value (binaryEncode w 6) hRounds
    (binaryEncode_value _ _ (const (by decide))) hSixFit
  obtain ⟨hCalls,_,hCallsG⟩ := binaryWordBitLength_spec w w six.value Nat.lt_two_pow_self
  rw [hSix,if_neg (show M*6 ≠ 0 by omega),mul_comm M 6] at hCalls
  refine ⟨hd,hGraphCount,hTrials,hCalls,hRounds,?_⟩
  change next.gates+board.gates+pp.gates+qq.gates+graphBase.gates+graphNum.gates+graph.gates+
      trialNum.gates+trialDen.gates+trials.gates+a2.gates+b2.gates+a4.gates+b4.gates+boostNum.gates+
      rounds.gates+six.gates+calls.gates = _
  rw [hNextG,hBoardG,hPPG,hQQG,hGraphBaseG,hGraphNumG,hGraphCountG,hTrialNumG,hTrialDenG,hTrialsG,
    hA2G,hB2G,hA4G,hB4G,hBoostNumG,hRoundsG,hSixG,hCallsG,binaryDNFDrawScheduleGateCount]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
/-- Binary correctness and a quadratic gate bound for all five schedule words. -/
theorem binaryDNFDrawSchedule_spec {b : ℕ} (p : BinaryDNFDrawRatios b)
    (hP : 0 < binaryValue b p.precisionNumerator) (hA : 0 < binaryValue b p.hitNumerator) :
    let D := binaryValue b p.dimension
    let P := binaryValue b p.precisionNumerator
    let Q := binaryValue b p.precisionDenominator
    let A := binaryValue b p.hitNumerator
    let B := binaryValue b p.hitDenominator
    let M := ⌈((B^4*2^20:ℕ):ℚ)/((A^4:ℕ):ℚ)⌉₊+1
    let w := binaryDNFDrawScheduleWidth b
    let out := binaryDNFDrawSchedule p
    binaryValue w out.value.dimension = D ∧
      binaryValue w out.value.graphSamples = ⌈((D*(D+1)*Q^2*4:ℕ):ℚ)/((P^2:ℕ):ℚ)⌉₊+1 ∧
      binaryValue w out.value.trials = ⌈((B*56:ℕ):ℚ)/((A*15:ℕ):ℚ)⌉₊+1 ∧
      binaryValue w out.value.weakCalls = Nat.log 2 (6*M)+1 ∧
      binaryValue w out.value.boostRounds = M ∧
      out.gates = binaryDNFDrawScheduleGateCount w := by
  let w := binaryDNFDrawScheduleWidth b
  let lift (x : BinaryWord b) := binaryWiden b x (3*b+24)
  have hW : ((2:ℕ)^b)^4*2^24 = 2^w := by
    rw [show w = b*4+24 by unfold w binaryDNFDrawScheduleWidth; omega,pow_add,pow_mul]
  have hLift (x : BinaryWord b) : binaryValue w (lift x) = binaryValue b x := binaryWiden_value _ _ _
  have hSpec := drawScheduleKernel_spec w (lift p.dimension) (lift p.precisionNumerator)
    (lift p.precisionDenominator) (lift p.hitNumerator) (lift p.hitDenominator)
    (D := binaryValue b p.dimension) (P := binaryValue b p.precisionNumerator)
    (Q := binaryValue b p.precisionDenominator) (A := binaryValue b p.hitNumerator)
    (B := binaryValue b p.hitDenominator) (X := 2^b)
    (hLift p.dimension) (hLift p.precisionNumerator) (hLift p.precisionDenominator)
    (hLift p.hitNumerator) (hLift p.hitDenominator) hP hA
    (Nat.succ_le_of_lt (binaryValue_lt b p.dimension)) (binaryValue_lt b p.precisionNumerator).le
    (binaryValue_lt b p.precisionDenominator).le (binaryValue_lt b p.hitNumerator).le
    (binaryValue_lt b p.hitDenominator).le hW
  simpa only [binaryDNFDrawSchedule,w,lift] using hSpec

end LeanPapers.LowRankCuts
