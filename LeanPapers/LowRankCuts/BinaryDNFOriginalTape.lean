import LeanPapers.LowRankCuts.BinaryDNFMarkSchedule
import LeanPapers.LowRankCuts.SerialRegisterStore

/-! The binary fairness cap is prepared from the original input parameters. -/

namespace LeanPapers.LowRankCuts

private def prepareDNFDimension {b : ℕ} (n : BinaryWord b) : BinaryWork (BinaryWord (b+1) × Bool) :=
  binaryAdd (b+1) (binaryWiden b n 1) (binaryZero (b+1)) true

private theorem prepareDNFDimension_spec {b : ℕ} (n : BinaryWord b) :
    binaryValue (b+1) (prepareDNFDimension n).value.1 = binaryValue b n+1 := by
  have hfit : binaryValue b n+1 < 2^(b+1) := by
    have hv := binaryValue_lt b n
    have hp : 0 < (2:ℕ)^b := by positivity
    rw [pow_succ]
    omega
  rw [prepareDNFDimension,binaryAdd_mod,binaryWiden_value,binaryValue_zero,add_zero,binaryBit,
    Nat.mod_eq_of_lt hfit]

private def originalCalibration {b : ℕ} (n : BinaryWord b) (ε : BinaryFraction b)
    (s r k : ℕ) : BinaryWork (Σ w, BinaryDNFScalarInputs w) :=
  let d := prepareDNFDimension n
  let c := binaryDNFCalibratedScalarInputs d.value.1 (binaryPadFraction (Nat.le_succ _) ε) s r k
  ⟨c.value,d.gates+c.gates⟩

private theorem originalCalibration_width {b : ℕ} (n : BinaryWord b) (ε : BinaryFraction b) (s r k : ℕ) :
    b ≤ (originalCalibration n ε s r k).value.1 :=
  (Nat.le_succ b).trans (Nat.le_add_right _ _)

private theorem originalCalibration_spec {b : ℕ} (n : BinaryWord b) (ε : BinaryFraction b) (s r k : ℕ)
    (hε : ε.Valid) (hp : 0 < ε.interpret) :
    (originalCalibration n ε s r k).value.2.Represents (binaryValue b n) s r k ε.interpret := by
  let a := binaryPadFraction (Nat.le_succ b) ε
  obtain ⟨ha,had⟩ := binaryPadFraction_spec (Nat.le_succ b) ε
  have hap : 0 < a.interpret := ha ▸ hp
  obtain ⟨hc,_⟩ := binaryDNFCalibratedScalarInputs_spec (prepareDNFDimension n).value.1 a s r k
    (prepareDNFDimension_spec n) (had.mpr hε) hap
  exact ha ▸ hc

private def padSlack {b w : ℕ} (h : b ≤ w) (x : BinaryWord b) : BinaryWord w :=
  cast (congrArg BinaryWord (Nat.add_sub_of_le h)) (binaryWiden b x (w-b))

private theorem padSlack_value {b w : ℕ} (h : b ≤ w) (x : BinaryWord b) :
    binaryValue w (padSlack h x) = binaryValue b x := by
  have castValue {u v : ℕ} (e : u = v) (a : BinaryWord u) :
      binaryValue v (cast (congrArg BinaryWord e) a) = binaryValue u a := by subst v; rfl
  rw [padSlack,castValue (Nat.add_sub_of_le h),binaryWiden_value]

/-- Decode an unsigned binary tape, with the least significant bit first. -/
def dnfTapeValue : List Bool → ℕ
  | [] => 0
  | x::xs => binaryBit x+2*dnfTapeValue xs

theorem dnfTapeValue_encode (b : ℕ) (x : BinaryWord b) :
    dnfTapeValue (encodeRegisterWord b x) = binaryValue b x := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [encodeRegisterWord,dnfTapeValue,binaryValue,ih]

attribute [local irreducible] originalCalibration binaryPrepareDNFFairDrawsFromScalars

private def prepareDNFCountTapes {b : ℕ} (p : BinaryDNFScalarInputs b) (r k : ℕ) (slack : BinaryWord b) :
    BinaryWork (List Bool × List Bool) :=
  let out := binaryPrepareDNFFairDrawsFromScalars p r k slack
  let w := binaryDNFDrawWidth (binaryDNFDrawScheduleWidth (binaryDNFScalarScheduleWidth p r k))
  let draws := encodeRegisterWord w out.value.draws
  let cap := encodeRegisterWord (w+1) out.value.cap
  ⟨(draws,cap),out.gates+draws.length+cap.length⟩

private def prepareDNFCountTapesFromCalibration {b : ℕ}
    (C : BinaryWork (Σ w, BinaryDNFScalarInputs w)) (h : b ≤ C.value.1)
    (r k : ℕ) (slack : BinaryWord b) : BinaryWork (List Bool × List Bool) :=
  let S := @padSlack b C.value.1 h slack
  let out := @prepareDNFCountTapes C.value.1 C.value.2 r k S
  ⟨out.value,C.gates+out.gates⟩

/-- The single entry point accepts the original dimension, accuracy and slack
words and the declared term, read and head bounds. Both outputs are bit tapes. -/
def binaryPrepareDNFFairCountTapes {b : ℕ} (n : BinaryWord b) (ε : BinaryFraction b)
    (s r k : ℕ) (slack : BinaryWord b) : BinaryWork (List Bool × List Bool) :=
  @prepareDNFCountTapesFromCalibration b (@originalCalibration b n ε s r k)
    (@originalCalibration_width b n ε s r k) r k slack

set_option maxHeartbeats 800000 in
theorem binaryPrepareDNFFairCountTapes_spec {b : ℕ} (n : BinaryWord b) (ε : BinaryFraction b)
    (s r k : ℕ) (slack : BinaryWord b) (hε : ε.Valid) (hp : 0 < ε.interpret) :
    let N := binaryValue b n
    let out := binaryPrepareDNFFairCountTapes n ε s r k slack
    dnfTapeValue out.value.1 = dnfFairTrainingBiasedDraws N s r k ε.interpret ∧
      dnfTapeValue out.value.2 = dnfFairTrainingCap N s r k ε.interpret (binaryValue b slack) ∧
      (dnfFairTrainingBiasedDraws N s r k ε.interpret : ℝ)*(1/2:ℝ)^(dnfTapeValue out.value.2) ≤
        (1/2:ℝ)^(binaryValue b slack) := by
  let C := originalCalibration n ε s r k
  let S := padSlack (originalCalibration_width n ε s r k) slack
  have hC : C.value.2.Represents (binaryValue b n) s r k ε.interpret :=
    originalCalibration_spec n ε s r k hε hp
  obtain ⟨_,hd,hc,_,hr⟩ := binaryPrepareDNFFairDrawsFromScalars_spec C.value.2 hC hp S
  have hS : binaryValue C.value.1 S = binaryValue b slack := padSlack_value _ _
  rw [hS] at hc hr
  simpa only [binaryPrepareDNFFairCountTapes,prepareDNFCountTapesFromCalibration,prepareDNFCountTapes,
    dnfTapeValue_encode,C,S] using ⟨hd,hc,hr⟩

end LeanPapers.LowRankCuts


