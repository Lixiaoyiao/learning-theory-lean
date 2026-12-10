import LeanPapers.LowRankCuts.FairBitBudget

/-! Binary comparisons for the executed capped Bernoulli rejection sampler. -/

namespace LeanPapers.LowRankCuts

def binaryBernoulliTrial {w : ℕ} (a b word : BinaryWord w) : BinaryWork (Option Bool) :=
  let accepted := binarySub w word b false
  let positive := binarySub w word a false
  ⟨if accepted.value.2 then some positive.value.2 else none, accepted.gates + positive.gates + 1⟩

theorem binaryBernoulliTrial_spec {w : ℕ} (a b word : BinaryWord w) :
    (binaryBernoulliTrial a b word).value = fairBernoulliTrial w (binaryValue w a) (binaryValue w b) word ∧
      (binaryBernoulliTrial a b word).gates = 14*w+1 := by
  let ap := binarySub w word a false
  let bp := binarySub w word b false
  have hA : ap.value.2 = decide (binaryValue w word < binaryValue w a) :=
    Bool.eq_iff_iff.mpr ((binarySub_borrow_iff w word a).trans decide_eq_true_iff.symm)
  have hB : bp.value.2 = decide (binaryValue w word < binaryValue w b) :=
    Bool.eq_iff_iff.mpr ((binarySub_borrow_iff w word b).trans decide_eq_true_iff.symm)
  have hAg := (binarySub_spec w word a false).2
  have hBg := (binarySub_spec w word b false).2
  constructor
  · change (if bp.value.2 then some ap.value.2 else none) = _
    rw [hA,hB]
    simp only [fairBernoulliTrial, decide_eq_true_eq]
  · change (binarySub w word b false).gates + (binarySub w word a false).gates + 1 = _
    rw [hBg,hAg]
    omega

def binaryBernoulliFirst {w : ℕ} (a b : BinaryWord w) :
    (cap : ℕ) → Samples (BinaryWord w) cap → BinaryWork (Option Bool)
  | 0, _ => ⟨none, 0⟩
  | cap+1, tape =>
    let trial := binaryBernoulliTrial a b tape.1
    match trial.value with
    | some v => ⟨some v, trial.gates⟩
    | none =>
      let tail := binaryBernoulliFirst a b cap tape.2
      ⟨tail.value, trial.gates + tail.gates⟩

theorem binaryBernoulliFirst_spec {w : ℕ} (a b : BinaryWord w) (cap : ℕ) (tape : Samples (BinaryWord w) cap) :
    (binaryBernoulliFirst a b cap tape).value = fairNatBernoulli w (binaryValue w a) (binaryValue w b) cap tape ∧
      (binaryBernoulliFirst a b cap tape).gates ≤ cap*(14*w+1) := by
  induction cap with
  | zero => simp [binaryBernoulliFirst, fairNatBernoulli, firstBernoulliTrial]
  | succ cap ih =>
    obtain ⟨hv, hg⟩ := binaryBernoulliTrial_spec a b tape.1
    cases h : (binaryBernoulliTrial a b tape.1).value with
    | none =>
      obtain ⟨ht,hc⟩ := ih tape.2
      constructor
      · simp only [binaryBernoulliFirst, h, fairNatBernoulli, firstBernoulliTrial, ← hv, Option.orElse]
        exact ht
      · simp only [binaryBernoulliFirst, h, hg, Nat.succ_mul]
        convert Nat.add_le_add_left hc (14*w+1) using 1 <;> ring
    | some v =>
      constructor
      · simp only [binaryBernoulliFirst, h, fairNatBernoulli, firstBernoulliTrial, ← hv, Option.orElse]
      · simp only [binaryBernoulliFirst, h, hg, Nat.succ_mul]
        omega

def binaryRationalBernoulli (q : ℚ) (cap : ℕ)
    (tape : Samples (BinaryWord (unsignedBits q.den)) cap) : BinaryWork (Option Bool) :=
  let w := unsignedBits q.den
  binaryBernoulliFirst (binaryEncode w q.num.natAbs) (binaryEncode w q.den) cap tape

theorem binaryRationalBernoulli_spec (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (cap : ℕ)
    (tape : Samples (BinaryWord (unsignedBits q.den)) cap) :
    (binaryRationalBernoulli q cap tape).value = fairRationalBernoulli q cap tape ∧
      (binaryRationalBernoulli q cap tape).gates ≤ 15*fairBernoulliInputBits (unsignedBits q.den) cap := by
  have hn : q.num.natAbs ≤ q.den := by
    have hp : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
    have he : (q.num.natAbs:ℚ) / (q.den:ℚ) = q := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
      exact q.num_div_den
    apply (Nat.cast_le (α := ℚ)).mp
    apply (div_le_one hp).mp
    rw [he]
    exact hq'
  let w := unsignedBits q.den
  have hden := unsignedBits_spec q.den
  have hnum := hn.trans_lt hden
  obtain ⟨hv,hg⟩ := binaryBernoulliFirst_spec (binaryEncode w q.num.natAbs) (binaryEncode w q.den) cap tape
  refine ⟨?_, ?_⟩
  · rw [binaryEncode_value w q.num.natAbs hnum, binaryEncode_value w q.den hden] at hv
    exact hv
  · refine hg.trans ?_
    unfold fairBernoulliInputBits
    have hw : 1 ≤ w := by unfold w unsignedBits; omega
    have h : 14*w+1 ≤ 15*w := by omega
    exact (Nat.mul_le_mul_left cap h).trans_eq (by ring)

end LeanPapers.LowRankCuts

