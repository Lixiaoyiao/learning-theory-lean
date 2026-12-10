import LeanPapers.LowRankCuts.BinaryDNFFairTrainingCap

/-! Binary arithmetic for the biased-draw count and fair-training rejection cap. -/

namespace LeanPapers.LowRankCuts

/-- Counts that have already been prepared by the DNF and boosting schedules. -/
structure BinaryDNFDrawParameters (b : ℕ) where
  dimension : BinaryWord b
  graphSamples : BinaryWord b
  trials : BinaryWord b
  weakCalls : BinaryWord b
  boostRounds : BinaryWord b

/-- The three multiplicative counters other than the sum of graph and
trial counts use `b` bits each. The sum needs `b+2` bits. -/
def binaryDNFDrawWidth (b : ℕ) : ℕ := b+(3*b+2)

/-- Compute the actual number of biased Bernoulli draws. Each graph sample
contributes two sets of coordinate flips and each trial contributes one
center-bit draw per coordinate. -/
def binaryDNFDrawCount {b : ℕ} (p : BinaryDNFDrawParameters b) :
    BinaryWork (BinaryWord (binaryDNFDrawWidth b)) :=
  let w := binaryDNFDrawWidth b
  let g := binaryWiden b p.graphSamples (3*b+2)
  let a := binaryWiden b p.trials (3*b+2)
  let graph := binaryAdd w g g false
  let total := binaryAdd w graph.value.1 a false
  let weak := binaryMul w total.value.1 b p.dimension
  let round := binaryMul w weak.value b p.weakCalls
  let count := binaryMul w round.value b p.boostRounds
  ⟨count.value,graph.gates+total.gates+weak.gates+round.gates+count.gates⟩

theorem binaryDNFDrawCount_spec {b : ℕ} (p : BinaryDNFDrawParameters b) :
    let d := binaryValue b p.dimension
    let g := binaryValue b p.graphSamples
    let a := binaryValue b p.trials
    let c := binaryValue b p.weakCalls
    let r := binaryValue b p.boostRounds
    let w := binaryDNFDrawWidth b
    let out := binaryDNFDrawCount p
    binaryValue w out.value = (d*g+d*g+d*a)*c*r ∧
      out.gates = w*(10+18*b) := by
  let d := binaryValue b p.dimension
  let g := binaryValue b p.graphSamples
  let a := binaryValue b p.trials
  let c := binaryValue b p.weakCalls
  let r := binaryValue b p.boostRounds
  let w := binaryDNFDrawWidth b
  let G := binaryWiden b p.graphSamples (3*b+2)
  let A := binaryWiden b p.trials (3*b+2)
  let graph := binaryAdd w G G false
  let total := binaryAdd w graph.value.1 A false
  let weak := binaryMul w total.value.1 b p.dimension
  let round := binaryMul w weak.value b p.weakCalls
  let count := binaryMul w round.value b p.boostRounds
  have hD : d < 2^b := binaryValue_lt _ _
  have hG : g < 2^b := binaryValue_lt _ _
  have hA : a < 2^b := binaryValue_lt _ _
  have hC : c < 2^b := binaryValue_lt _ _
  have hR : r < 2^b := binaryValue_lt _ _
  have hTotal : g+g+a < 2^(b+2) := by
    rw [pow_succ,pow_succ]
    omega
  have hWeak : d*(g+g+a) < 2^(b+(b+2)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hD hTotal
  have hRound : c*(d*(g+g+a)) < 2^(b+(b+(b+2))) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hC hWeak
  have hCount : r*(c*(d*(g+g+a))) < 2^w := by
    rw [show w = b+(b+(b+(b+2))) by unfold w binaryDNFDrawWidth; omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hR hRound
  have hTotalW : g+g+a < 2^w := hTotal.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold w binaryDNFDrawWidth; omega))
  have hWeakW : d*(g+g+a) < 2^w := hWeak.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold w binaryDNFDrawWidth; omega))
  have hRoundW : c*(d*(g+g+a)) < 2^w := hRound.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold w binaryDNFDrawWidth; omega))
  have hGraphV : binaryValue w graph.value.1 = g+g := by
    change binaryValue w (binaryAdd w G G false).value.1 = _
    rw [binaryAdd_mod,show binaryValue w G = g from binaryWiden_value _ _ _,binaryBit,add_zero]
    exact Nat.mod_eq_of_lt (show g+g < 2^w by omega)
  have hTotalV : binaryValue w total.value.1 = g+g+a := by
    change binaryValue w (binaryAdd w graph.value.1 A false).value.1 = _
    rw [binaryAdd_mod,hGraphV,show binaryValue w A = a from binaryWiden_value _ _ _,binaryBit,add_zero]
    exact Nat.mod_eq_of_lt hTotalW
  have hWeakV : binaryValue w weak.value = d*(g+g+a) := by
    change binaryValue w (binaryMul w total.value.1 b p.dimension).value = _
    rw [(binaryMul_spec _ _ _ _).1,hTotalV,Nat.mod_eq_of_lt hWeakW]
  have hRoundV : binaryValue w round.value = c*(d*(g+g+a)) := by
    change binaryValue w (binaryMul w weak.value b p.weakCalls).value = _
    rw [(binaryMul_spec _ _ _ _).1,hWeakV,Nat.mod_eq_of_lt hRoundW]
  constructor
  · change binaryValue w (binaryMul w round.value b p.boostRounds).value = (d*g+d*g+d*a)*c*r
    rw [(binaryMul_spec _ _ _ _).1,hRoundV,Nat.mod_eq_of_lt hCount]
    ring
  · change graph.gates+total.gates+weak.gates+round.gates+count.gates = _
    rw [show graph.gates = _ from (binaryAdd_spec _ _ _ _).2,
      show total.gates = _ from (binaryAdd_spec _ _ _ _).2,
      show weak.gates = _ from (binaryMul_spec _ _ _ _).2,
      show round.gates = _ from (binaryMul_spec _ _ _ _).2,
      show count.gates = _ from (binaryMul_spec _ _ _ _).2]
    ring

/-- Correctness of the supplied parameter registers for the DNF schedule. -/
structure BinaryDNFDrawParameters.Represents {b : ℕ} (p : BinaryDNFDrawParameters b)
    (n s r k : ℕ) (ε : ℚ) : Prop where
  dimension : binaryValue b p.dimension = n+1
  graphSamples : binaryValue b p.graphSamples = rationalCommonDNFGraphSamples (n+1) s r k (ε/8)
  trials : binaryValue b p.trials = rationalDNFTrialCount s r k (ε/8)
  weakCalls : binaryValue b p.weakCalls =
    (rationalLogarithmicBoostParameters (rationalDNFAgnosticStep s r k ε)).weakCalls
  boostRounds : binaryValue b p.boostRounds = rationalBoostCap (rationalDNFAgnosticStep s r k ε)

theorem binaryDNFDrawCount_realizes {b n s r k : ℕ} {ε : ℚ} (p : BinaryDNFDrawParameters b)
    (h : p.Represents n s r k ε) :
    binaryValue (binaryDNFDrawWidth b) (binaryDNFDrawCount p).value = dnfFairTrainingBiasedDraws n s r k ε := by
  have hv := (binaryDNFDrawCount_spec p).1
  rw [h.dimension,h.graphSamples,h.trials,h.weakCalls,h.boostRounds] at hv
  exact hv

/-- Produce both the draw-count register and the rejection cap from the
same five schedule registers. Widening is zero-padding of the wires. -/
def binaryDNFDrawCountAndCap {b : ℕ} (p : BinaryDNFDrawParameters b) (slack : BinaryWord b) :
    BinaryWork (BinaryWord (binaryDNFDrawWidth b) × BinaryWord (binaryDNFDrawWidth b+1)) :=
  let draws := binaryDNFDrawCount p
  let cap := binaryFairTrainingCap (binaryDNFDrawWidth b) draws.value (binaryWiden b slack (3*b+2))
  ⟨(draws.value,cap.value),draws.gates+cap.gates⟩

/-- The computed cap is the one used by the fair DNF training tape and
satisfies the rejection-mass threshold. Both arithmetic circuits are
accounted for by the exact gate polynomial. -/
theorem binaryDNFDrawCountAndCap_spec {b n s r k : ℕ} {ε : ℚ} (p : BinaryDNFDrawParameters b)
    (h : p.Represents n s r k ε) (slack : BinaryWord b) :
    let w := binaryDNFDrawWidth b
    let out := binaryDNFDrawCountAndCap p slack
    binaryValue w out.value.1 = dnfFairTrainingBiasedDraws n s r k ε ∧
      binaryValue (w+1) out.value.2 = dnfFairTrainingCap n s r k ε (binaryValue b slack) ∧
      out.gates = w*(10+18*b)+(w+1)*(5*(w+1)+1) ∧
      (dnfFairTrainingBiasedDraws n s r k ε : ℝ)*(1/2:ℝ)^(binaryValue (w+1) out.value.2) ≤
        (1/2:ℝ)^(binaryValue b slack) := by
  let w := binaryDNFDrawWidth b
  let draws := binaryDNFDrawCount p
  let S := binaryWiden b slack (3*b+2)
  have hS : binaryValue w S = binaryValue b slack := binaryWiden_value _ _ _
  have hd := binaryDNFDrawCount_realizes p h
  obtain ⟨hc,hg,hr⟩ := binaryDNFFairTrainingCap_spec n s r k ε w draws.value S hd
  change binaryValue (w+1) (binaryFairTrainingCap w draws.value S).value = _ at hc
  change (binaryFairTrainingCap w draws.value S).gates = _ at hg
  change _ * (1/2:ℝ)^(binaryValue (w+1) (binaryFairTrainingCap w draws.value S).value) ≤ _ at hr
  rw [hS] at hc hr
  refine ⟨hd,hc,?_,hr⟩
  change draws.gates+(binaryFairTrainingCap w draws.value S).gates = _
  rw [(binaryDNFDrawCount_spec p).2,hg]

end LeanPapers.LowRankCuts
