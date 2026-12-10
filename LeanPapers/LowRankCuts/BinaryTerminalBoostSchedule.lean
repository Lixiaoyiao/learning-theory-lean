import LeanPapers.LowRankCuts.BinaryPrefixSchedule

/-! Exact terminal and boosting sample counts from the unsigned binary
numerator and denominator of the spectral learner accuracy. -/

namespace LeanPapers.LowRankCuts

private theorem sampleMul_spec (W : ℕ) (a b : BinaryWord W) {x y : ℕ}
    (ha : binaryValue W a = x) (hb : binaryValue W b = y) (hfit : x*y < 2^W) :
    binaryValue W (binaryMul W b W a).value = x*y ∧ (binaryMul W b W a).gates = 6*W^2 := by
  obtain ⟨hv,hg⟩ := binaryMul_spec W b W a
  refine ⟨?_,hg.trans (by ring)⟩
  rw [hv,ha,hb,Nat.mod_eq_of_lt hfit]

private def binaryIncrementWord (W : ℕ) (a : BinaryWord W) : BinaryWork (BinaryWord W) :=
  let out := binaryAdd W a (binaryZero W) true
  ⟨out.value.1,out.gates⟩

private theorem binaryIncrementWord_spec (W : ℕ) (a : BinaryWord W) {v : ℕ}
    (hv : binaryValue W a = v) (hfit : v+1 < 2^W) :
    binaryValue W (binaryIncrementWord W a).value = v+1 ∧
      (binaryIncrementWord W a).gates = 5*W := by
  unfold binaryIncrementWord
  constructor
  · rw [binaryAdd_mod,binaryValue_zero,hv,add_zero,binaryBit,Nat.mod_eq_of_lt hfit]
  · exact (binaryAdd_spec _ _ _ _).2

private theorem ceil_ratio_le_num (a d : ℕ) (hd : 0 < d) :
    ⌈(a:ℚ)/(d:ℚ)⌉₊ ≤ a := by
  apply Nat.ceil_le.mpr
  have hd₁ : (1:ℚ) ≤ (d:ℚ) := by exact_mod_cast hd
  apply (div_le_iff₀ (show (0:ℚ) < (d:ℚ) by linarith)).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ (Nat.cast_nonneg a : (0:ℚ) ≤ a)

private def binaryScaledSampleCount (W : ℕ) (scale q p : BinaryWord W) : BinaryWork (BinaryWord W) :=
  let product := binaryMul W scale W q
  let ratio := binaryCeilDiv W product.value p
  let out := binaryIncrementWord W ratio.value
  ⟨out.value,product.gates+ratio.gates+out.gates⟩

private theorem binaryScaledSampleCount_spec (W : ℕ) (s q p : BinaryWord W) {S Q P : ℕ}
    (hs : binaryValue W s = S) (hq : binaryValue W q = Q) (hp : binaryValue W p = P)
    (hP : 0 < P) (hfit : Q*S+1 < 2^W) :
    let out := binaryScaledSampleCount W s q p
    binaryValue W out.value = ⌈((Q*S:ℕ):ℚ)/(P:ℚ)⌉₊+1 ∧
      out.gates = 6*W^2+binaryCeilDivGateCount W+5*W := by
  let prod := binaryMul W s W q
  let ratio := binaryCeilDiv W prod.value p
  obtain ⟨hProd,hProdG⟩ := sampleMul_spec W q s hq hs ((Nat.lt_succ_self _).trans hfit)
  have hvp : 0 < binaryValue W p := hp.symm ▸ hP
  obtain ⟨hRatio,hRatioG⟩ := binaryCeilDiv_spec W prod.value p hvp
  change binaryValue W prod.value = _ at hProd
  rw [hProd,hp] at hRatio
  have hQ := ceil_ratio_le_num (Q*S) P hP
  obtain ⟨hv,hvg⟩ := binaryIncrementWord_spec W ratio.value hRatio
    ((Nat.add_le_add_right hQ 1).trans_lt hfit)
  exact ⟨hv,by
    change prod.gates+ratio.gates+(binaryIncrementWord W ratio.value).gates = _
    rw [show prod.gates = _ from hProdG,show ratio.gates = _ from hRatioG,hvg]⟩

private theorem boost_rounds_ratio (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    rationalTrainingRounds ((p:ℚ)/(q:ℚ)) = ⌈((q^4*2^36:ℕ):ℚ)/((p^4:ℕ):ℚ)⌉₊+1 := by
  unfold rationalTrainingRounds rationalBoostCap
  congr 2
  unfold rationalAgnosticBoostStep
  have hp₀ : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq₀ : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp [hp₀,hq₀]
  ring

private theorem boost_samples_ratio (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (rationalTrainingParameters ((p:ℚ)/(q:ℚ))).blockSize =
      ⌈((q^4*2^42:ℕ):ℚ)/((p^4:ℕ):ℚ)⌉₊+1 := by
  unfold rationalTrainingParameters rationalLogarithmicBoostParameters
  dsimp only [RationalBoostParameters.blockSize]
  congr 2
  unfold rationalAgnosticBoostStep
  have hp₀ : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq₀ : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp [hp₀,hq₀]
  ring

private theorem terminal_samples_ratio (d p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    rationalBlockSamples (rationalTerminalTolerance d ((p:ℚ)/(q:ℚ))) =
      ⌈((q^4*((d+1)^2*2^30):ℕ):ℚ)/((p^4:ℕ):ℚ)⌉₊+1 := by
  unfold rationalBlockSamples
  congr 2
  unfold rationalTerminalTolerance
  have hp₀ : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq₀ : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp [hp₀,hq₀]
  ring

private theorem agnostic_step_ratio (p q : ℕ) (hq : 0 < q) :
    rationalAgnosticBoostStep ((p:ℚ)/(q:ℚ)) = ((p^2:ℕ):ℚ)/((q^2*2^17:ℕ):ℚ) := by
  unfold rationalAgnosticBoostStep
  have hq₀ : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp [hq₀]
  ring

structure TerminalBoostScheduleWords (W : ℕ) where
  rounds : BinaryWord W
  validationSamples : BinaryWord W
  terminalSamples : BinaryWord W
  stepNumerator : BinaryWord W
  stepDenominator : BinaryWord W

private def terminalBoostKernel (W : ℕ) (d p q : BinaryWord W) :
    BinaryWork (TerminalBoostScheduleWords W) :=
  let pd := binaryMul W p W p
  let qd := binaryMul W q W q
  let p4 := binaryMul W pd.value W pd.value
  let q4 := binaryMul W qd.value W qd.value
  let dim := binaryIncrementWord W d
  let dim2 := binaryMul W dim.value W dim.value
  let scale := binaryMul W (binaryEncode W (2^30)) W dim2.value
  let rounds := binaryScaledSampleCount W (binaryEncode W (2^36)) q4.value p4.value
  let validation := binaryScaledSampleCount W (binaryEncode W (2^42)) q4.value p4.value
  let terminal := binaryScaledSampleCount W scale.value q4.value p4.value
  let stepDenom := binaryMul W (binaryEncode W (2^17)) W qd.value
  ⟨⟨rounds.value,validation.value,terminal.value,pd.value,stepDenom.value⟩,
    pd.gates+qd.gates+p4.gates+q4.gates+dim.gates+dim2.gates+scale.gates+
      rounds.gates+validation.gates+terminal.gates+stepDenom.gates⟩

def binaryTerminalBoostScheduleWidth (n : ℕ) : ℕ := n+(5*n+44)

def binaryTerminalBoostScheduleGates (n : ℕ) : ℕ :=
  let W := binaryTerminalBoostScheduleWidth n
  60*W^2+3*binaryCeilDivGateCount W+20*W

/-- Prepare the exact spectral sample sizes and the unnormalized rational
boost step. A common input width covers the terminal dimension and the two
accuracy words. -/
def binaryTerminalBoostSchedule (n : ℕ) (d num den : BinaryWord n) :
    BinaryWork (TerminalBoostScheduleWords (binaryTerminalBoostScheduleWidth n)) :=
  let widen := fun x : BinaryWord n => binaryWiden n x (5*n+44)
  terminalBoostKernel (binaryTerminalBoostScheduleWidth n) (widen d) (widen num) (widen den)

set_option maxHeartbeats 900000 in
private theorem terminalBoostKernel_spec (W : ℕ) (d p q : BinaryWord W) {D P Q X : ℕ}
    (hd : binaryValue W d = D) (hp : binaryValue W p = P) (hq : binaryValue W q = Q)
    (hp₀ : 0 < P) (hq₀ : 0 < Q) (hD : D+1 ≤ X) (hP : P ≤ X) (hQ : Q ≤ X)
    (hX : 0 < X) (hW : X^6*2^44 ≤ 2^W) :
    let ε := (P:ℚ)/(Q:ℚ)
    let out := terminalBoostKernel W d p q
    binaryValue W out.value.rounds = rationalTrainingRounds ε ∧
      binaryValue W out.value.validationSamples = (rationalTrainingParameters ε).blockSize ∧
      binaryValue W out.value.terminalSamples = rationalBlockSamples (rationalTerminalTolerance D ε) ∧
      (binaryValue W out.value.stepNumerator : ℚ)/(binaryValue W out.value.stepDenominator : ℚ) =
        rationalAgnosticBoostStep ε ∧
      out.gates = 60*W^2+3*binaryCeilDivGateCount W+20*W := by
  let pd := binaryMul W p W p
  let qd := binaryMul W q W q
  let p4 := binaryMul W pd.value W pd.value
  let q4 := binaryMul W qd.value W qd.value
  let dim := binaryIncrementWord W d
  let dim2 := binaryMul W dim.value W dim.value
  let scale := binaryMul W (binaryEncode W (2^30)) W dim2.value
  let rounds := binaryScaledSampleCount W (binaryEncode W (2^36)) q4.value p4.value
  let validation := binaryScaledSampleCount W (binaryEncode W (2^42)) q4.value p4.value
  let terminal := binaryScaledSampleCount W scale.value q4.value p4.value
  let stepDenom := binaryMul W (binaryEncode W (2^17)) W qd.value
  have hOne : 1 ≤ X^6 := one_le_pow₀ (Nat.succ_le_of_lt hX)
  have hCap : X^6*4398046511104+1 < 2^W := by
    have hbound : X^6*17592186044416 ≤ 2^W := by simpa only [Nat.reducePow] using hW
    omega
  have fit {z c : ℕ} (hz : z ≤ X^6) (hc : c ≤ 4398046511104) : z*c+1 < 2^W :=
    (Nat.add_le_add_right (Nat.mul_le_mul hz hc) _).trans_lt hCap
  have pureFit {z : ℕ} (hz : z ≤ X^6) : z < 2^W := by
    have h := fit hz (show (1:ℕ) ≤ 4398046511104 by decide)
    rw [Nat.mul_one] at h
    exact (Nat.lt_succ_self _).trans h
  have constFit {c : ℕ} (hc : c ≤ 4398046511104) : c < 2^W := by
    have h := fit hOne hc
    rw [Nat.one_mul] at h
    exact (Nat.lt_succ_self _).trans h
  have hP₂ : P^2 ≤ X^6 := (Nat.pow_le_pow_left hP _).trans (Nat.pow_le_pow_right hX (by decide))
  have hQ₂ : Q^2 ≤ X^6 := (Nat.pow_le_pow_left hQ _).trans (Nat.pow_le_pow_right hX (by decide))
  have hP₄ : P^4 ≤ X^6 := (Nat.pow_le_pow_left hP _).trans (Nat.pow_le_pow_right hX (by decide))
  have hQ₄ : Q^4 ≤ X^6 := (Nat.pow_le_pow_left hQ _).trans (Nat.pow_le_pow_right hX (by decide))
  have hD₂ : (D+1)^2 ≤ X^6 := (Nat.pow_le_pow_left hD _).trans (Nat.pow_le_pow_right hX (by decide))
  have hT : Q^4*(D+1)^2 ≤ X^6 := by
    rw [show 6 = 4+2 by decide,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hQ _) (Nat.pow_le_pow_left hD _)
  obtain ⟨hpv,hpg⟩ := sampleMul_spec W p p hp hp (by rw [← pow_two]; exact pureFit hP₂)
  obtain ⟨hqv,hqg⟩ := sampleMul_spec W q q hq hq (by rw [← pow_two]; exact pureFit hQ₂)
  change binaryValue W pd.value = _ at hpv
  change binaryValue W qd.value = _ at hqv
  rw [← pow_two] at hpv hqv
  obtain ⟨hp4,hp4g⟩ := sampleMul_spec W pd.value pd.value hpv hpv
    (by rw [← pow_two,← pow_mul]; exact pureFit hP₄)
  obtain ⟨hq4,hq4g⟩ := sampleMul_spec W qd.value qd.value hqv hqv
    (by rw [← pow_two,← pow_mul]; exact pureFit hQ₄)
  rw [← pow_two,← pow_mul] at hp4 hq4
  change binaryValue W p4.value = P^4 at hp4
  change binaryValue W q4.value = Q^4 at hq4
  obtain ⟨hdim,hdimg⟩ := binaryIncrementWord_spec W d hd
    (pureFit (hD.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hX (show 1 ≤ 6 by decide))))
  obtain ⟨hdim2,hdim2g⟩ := sampleMul_spec W dim.value dim.value hdim hdim
    (by rw [← pow_two]; exact pureFit hD₂)
  change binaryValue W dim2.value = _ at hdim2
  rw [← pow_two] at hdim2
  have hc30 : 2^30 < (2:ℕ)^W := constFit (by decide)
  have hc36 : 2^36 < (2:ℕ)^W := constFit (by decide)
  have hc42 : 2^42 < (2:ℕ)^W := constFit (by decide)
  have hc17 : 2^17 < (2:ℕ)^W := constFit (by decide)
  obtain ⟨hscale,hscaleg⟩ := sampleMul_spec W dim2.value (binaryEncode W (2^30))
    hdim2 (binaryEncode_value _ _ hc30) ((Nat.lt_succ_self _).trans (fit hD₂ (by decide)))
  change binaryValue W scale.value = _ at hscale
  have hpPow : 0 < P^4 := pow_pos hp₀ _
  obtain ⟨hrv,hrg⟩ := binaryScaledSampleCount_spec W (binaryEncode W (2^36)) q4.value p4.value
    (binaryEncode_value _ _ hc36) hq4 hp4 hpPow (fit hQ₄ (by decide))
  obtain ⟨hvv,hvg⟩ := binaryScaledSampleCount_spec W (binaryEncode W (2^42)) q4.value p4.value
    (binaryEncode_value _ _ hc42) hq4 hp4 hpPow (fit hQ₄ (by decide))
  obtain ⟨htv,htg⟩ := binaryScaledSampleCount_spec W scale.value q4.value p4.value
    hscale hq4 hp4 hpPow (by rw [← mul_assoc]; exact fit hT (by decide))
  obtain ⟨hsv,hsg⟩ := sampleMul_spec W qd.value (binaryEncode W (2^17))
    hqv (binaryEncode_value _ _ hc17) ((Nat.lt_succ_self _).trans (fit hQ₂ (by decide)))
  refine ⟨hrv.trans (boost_rounds_ratio P Q hp₀ hq₀).symm,
    hvv.trans (boost_samples_ratio P Q hp₀ hq₀).symm,
    htv.trans (terminal_samples_ratio D P Q hp₀ hq₀).symm,?_,?_⟩
  · change (binaryValue W pd.value:ℚ)/(binaryValue W stepDenom.value:ℚ) = _
    rw [hpv,show binaryValue W stepDenom.value = _ from hsv,agnostic_step_ratio P Q hq₀]
  · change pd.gates+qd.gates+p4.gates+q4.gates+dim.gates+dim2.gates+scale.gates+
      rounds.gates+validation.gates+terminal.gates+stepDenom.gates = _
    rw [show pd.gates = _ from hpg,show qd.gates = _ from hqg,
      show p4.gates = _ from hp4g,show q4.gates = _ from hq4g,
      hdimg,show dim2.gates = _ from hdim2g,show scale.gates = _ from hscaleg,
      hrg,hvg,htg,show stepDenom.gates = _ from hsg]
    ring

/-- All three sample counts and the step used by the rational spectral
learner agree with the binary preparation, whose exact gate count is
quadratic in the width of the supplied words. -/
theorem binaryTerminalBoostSchedule_spec (n : ℕ) (d num den : BinaryWord n)
    (hp : 0 < binaryValue n num) (hq : 0 < binaryValue n den) :
    let W := binaryTerminalBoostScheduleWidth n
    let ε := (binaryValue n num : ℚ)/(binaryValue n den : ℚ)
    let out := binaryTerminalBoostSchedule n d num den
    binaryValue W out.value.rounds = rationalTrainingRounds ε ∧
      binaryValue W out.value.validationSamples = (rationalTrainingParameters ε).blockSize ∧
      binaryValue W out.value.terminalSamples =
        rationalBlockSamples (rationalTerminalTolerance (binaryValue n d) ε) ∧
      (binaryValue W out.value.stepNumerator : ℚ)/(binaryValue W out.value.stepDenominator : ℚ) =
        rationalAgnosticBoostStep ε ∧
      out.gates = binaryTerminalBoostScheduleGates n := by
  let W := binaryTerminalBoostScheduleWidth n
  let X := (2:ℕ)^n
  have hWidth : X^6*2^44 ≤ 2^W := by
    rw [show W = n*6+44 by unfold W binaryTerminalBoostScheduleWidth; omega,pow_add,pow_mul]
  exact terminalBoostKernel_spec W (binaryWiden n d (5*n+44))
    (binaryWiden n num (5*n+44)) (binaryWiden n den (5*n+44))
    (binaryWiden_value n d _) (binaryWiden_value n num _) (binaryWiden_value n den _)
    hp hq (Nat.succ_le_of_lt (binaryValue_lt n d))
    (binaryValue_lt n num).le (binaryValue_lt n den).le (by positivity) hWidth

end LeanPapers.LowRankCuts
