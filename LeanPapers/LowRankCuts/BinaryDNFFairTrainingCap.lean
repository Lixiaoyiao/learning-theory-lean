import LeanPapers.LowRankCuts.BinaryConfidenceSchedule
import LeanPapers.LowRankCuts.FairDNFTrainingConfidence

/-! Exact binary preparation of the capped fair-bit rejection limit. -/

namespace LeanPapers.LowRankCuts

/-- A bitlength scan followed by addition of the encoded slack. The carry
handles the convention that unsignedBits of zero is one. -/
def binaryFairTrainingCap (n : ℕ) (draws slack : BinaryWord n) : BinaryWork (BinaryWord (n+1)) :=
  let length := binaryWordBitLength (n+1) n draws
  let cap := binaryAdd (n+1) length.value.1 (binaryZeroExtend n slack) (!length.value.2)
  ⟨cap.value.1,length.gates+1+cap.gates⟩

theorem binaryFairTrainingCap_spec (n : ℕ) (draws slack : BinaryWord n) :
    let out := binaryFairTrainingCap n draws slack
    binaryValue (n+1) out.value = unsignedBits (binaryValue n draws)+binaryValue n slack ∧
      out.gates = (n+1)*(5*(n+1)+1) := by
  let N := binaryValue n draws
  let S := binaryValue n slack
  let length := binaryWordBitLength (n+1) n draws
  let carry := !length.value.2
  let cap := binaryAdd (n+1) length.value.1 (binaryZeroExtend n slack) carry
  obtain ⟨hV,hPos,hG⟩ := binaryWordBitLength_spec (n+1) n draws
    ((Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  change binaryValue (n+1) length.value.1 = (if N = 0 then 0 else Nat.log 2 N+1) at hV
  change length.value.2 = true ↔ 0 < N at hPos
  have hN : N < 2^n := binaryValue_lt n draws
  have hS : S < 2^n := binaryValue_lt n slack
  have hLen : binaryValue (n+1) length.value.1 ≤ n := by
    rw [hV]
    by_cases hn : N = 0
    · simp [hn]
    · rw [if_neg hn]
      exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hn hN)
  have hLength : binaryValue (n+1) length.value.1+binaryBit carry = unsignedBits N := by
    by_cases h : N = 0
    · have hf : length.value.2 = false := Bool.eq_false_of_not_eq_true (fun hh => (Nat.ne_of_gt (hPos.mp hh)) h)
      simp [carry,hf,binaryBit,hV,h,unsignedBits]
    · have ht : length.value.2 = true := hPos.mpr (Nat.pos_of_ne_zero h)
      simp [carry,ht,binaryBit,hV,h,unsignedBits]
  have hCarry : binaryBit carry ≤ 1 := by cases carry <;> decide
  have hUn : binaryValue (n+1) length.value.1+S+binaryBit carry < 2^(n+1) := by
    rw [pow_succ]
    have hn : n < 2^n := Nat.lt_two_pow_self
    omega
  constructor
  · change binaryValue (n+1) cap.value.1 = unsignedBits N+S
    rw [show cap = _ from rfl,binaryAdd_mod,binaryZeroExtend_value,
      Nat.mod_eq_of_lt hUn,add_right_comm,hLength]
  · change length.gates+1+cap.gates = _
    rw [show length.gates = _ from hG,show cap.gates = _ from (binaryAdd_spec _ _ _ _).2]
    ring

/-- From encoded draw count and slack, prepare the cap used by the actual
fair DNF training tape. The same cap satisfies its rejection-mass bound. -/
theorem binaryDNFFairTrainingCap_spec (n s r k : ℕ) (ε : ℚ) (b : ℕ)
    (draws slack : BinaryWord b) (hDraws : binaryValue b draws = dnfFairTrainingBiasedDraws n s r k ε) :
    let out := binaryFairTrainingCap b draws slack
    binaryValue (b+1) out.value = dnfFairTrainingCap n s r k ε (binaryValue b slack) ∧
      out.gates = (b+1)*(5*(b+1)+1) ∧
      (dnfFairTrainingBiasedDraws n s r k ε : ℝ) * (1/2:ℝ)^(binaryValue (b+1) out.value) ≤
        (1/2:ℝ)^(binaryValue b slack) := by
  obtain ⟨hv,hg⟩ := binaryFairTrainingCap_spec b draws slack
  rw [hDraws] at hv
  refine ⟨hv,hg,?_⟩
  rw [hv]
  exact fairTrainingCap_scale (dnfFairTrainingBiasedDraws n s r k ε) (binaryValue b slack)

end LeanPapers.LowRankCuts
