import LeanPapers.LowRankCuts.FairDNFSerialLaw
import LeanPapers.LowRankCuts.BinaryDNFOracleGrowth
import LeanPapers.LowRankCuts.HalfspaceSerialInput

/-! The DNF learner from packed fair bits, with initial loading and membership
transfers included in the arithmetic executor's cost. The capped decoding
step determines acceptance before training. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law)

def trainAcceptedSource {A T P : Type*} (sampler : A → Option T) (train : T → BinaryWork P)
    (source : A) : BinaryWork (Option P) :=
  match sampler source with
  | none => ⟨none, 0⟩
  | some tape =>
    let out := train tape
    ⟨some out.value, out.gates⟩

theorem trainAcceptedSource_value {A T P : Type*} (sampler : A → Option T) (train : T → BinaryWork P)
    (source : A) :
    (trainAcceptedSource sampler train source).value = (sampler source).map (fun t => (train t).value) := by
  cases h : sampler source <;> simp only [trainAcceptedSource, h, Option.map_none, Option.map_some]

theorem binaryTrainFromSerialTape_load {A P : Type*} {B : ℕ} (codec : A ≃ Cube (Fin B))
    (run : A → BinaryWork P) (bits : Cube (Fin B)) :
    binaryTrainFromSerialTape codec run bits =
      ⟨(run (codec.symm bits)).value, (loadSerialBits bits).gates + (run (codec.symm bits)).gates⟩ := by
  have h := funext (loadSerialBits_spec bits).1
  simp only [binaryTrainFromSerialTape, h]

macro "dnfTrainFromPackedFairBits(" n:term "," s:term "," r:term "," k:term "," eps:term ","
    cap:term "," f:term "," bits:term ")" : term =>
  `(let code := (dnfFairTrainingCodec($n,$s,$r,$k,$eps,$cap));
     binaryTrainFromSerialTape code.equiv (trainAcceptedSource (dnfFairTrainingSampler($n,$s,$r,$k,$eps,$cap))
       (fun t => binaryDNFAgnosticWithOracleTransfers($n,$s,$r,$k,$eps,$f,t))) ($bits))
private theorem add_load_budget {b g p cb cg : ℕ} (h₀ : 1 ≤ p)
    (hb : b ≤ 2^(cb*p)) (hg : g ≤ 2^(cg*p)) :
    b*b+b+g ≤ 2^((2*cb+cg+2)*p) := by
  let C := (2*cb+cg)*p
  have hcb : cb*p ≤ C := Nat.mul_le_mul_right _ (by omega)
  have hcg : cg*p ≤ C := Nat.mul_le_mul_right _ (by omega)
  have hB := hb.trans (Nat.pow_le_pow_right (by decide) hcb)
  have hG := hg.trans (Nat.pow_le_pow_right (by decide) hcg)
  have hBB : b*b ≤ 2^C := by
    have h := Nat.mul_le_mul hb hb
    rw [← pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by unfold C; rw [Nat.add_mul, Nat.mul_assoc]; omega))
  have h3 : b*b+b+g ≤ 2^C*3 := by omega
  have h4 : (3:ℕ) ≤ 2^(2*p) :=
    (by decide : (3:ℕ) ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine h3.trans ((Nat.mul_le_mul_left (2^C) h4).trans_eq ?_)
  rw [← pow_add, Nat.add_mul]

set_option maxHeartbeats 850000 in
theorem dnfTrainFromPackedFairBits_quasipolynomial (r slack : ℕ) : ∃ c : ℕ,
    ∀ (n s k : ℕ) (ε : ℚ) (hε : 0 < ε) (_ : ε < 1/2) (f : Cube (Fin (n+1)) → Bool),
      let cap := dnfFairTrainingCap n s r k ε slack
      let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
      let x : DNFResourceInput := ⟨n+1, s, k, ε/8, by positivity⟩
      ∀ bits : Cube (Fin codec.width),
        (dnfTrainFromPackedFairBits(n,s,r,k,ε,cap,f,bits)).gates ≤ 2^(c*dnfBinaryScale x) := by
  obtain ⟨cb,hb⟩ := dnfFairTrainingBits_quasipolynomial r slack
  obtain ⟨cg,hg⟩ := (dnfBinaryOracleSteps_growth r).cap
  refine ⟨2*cb+cg+2, fun n s k ε hε hε' f bits => ?_⟩
  let cap := dnfFairTrainingCap n s r k ε slack
  let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
  let sampler := dnfFairTrainingSampler(n,s,r,k,ε,cap)
  let run := fun t : RationalDNFTrainingTape n s r k ε => binaryDNFAgnosticWithOracleTransfers(n,s,r,k,ε,f,t)
  let x : DNFResourceInput := ⟨n+1, s, k, ε/8, by positivity⟩
  let p := dnfBinaryScale x
  have hB : codec.width ≤ 2^(cb*p) :=
    (dnfFairTrainingCodec_width n s r k ε cap).trans_le (hb n s k ε hε)
  have ht : (trainAcceptedSource sampler run (codec.equiv.symm bits)).gates ≤ 2^(cg*p) := by
    cases h : sampler (codec.equiv.symm bits) with
    | none => simp only [trainAcceptedSource, h, Nat.zero_le]
    | some tape =>
      have hc := (binaryDNFAgnosticWithOracleTransfers_spec n s r k hε hε' f tape).1
      change (run tape).gates ≤ dnfBinaryOracleSteps r x at hc
      simp only [trainAcceptedSource, h]
      exact hc.trans (hg x)
  change (binaryTrainFromSerialTape codec.equiv (trainAcceptedSource sampler run) bits).gates ≤ _
  rw [binaryTrainFromSerialTape_load]
  exact (Nat.add_le_add (loadSerialBits_spec bits).2 ht).trans
    (add_load_budget (dnfBinaryScale_ge_one x) hB (le_refl (2^(cg*p))))

set_option maxHeartbeats 850000 in
/-- On capped fair-bit input, rejected sampling attempts contribute zero to
the success probability. All accepted tapes use the exact adaptive trainer. -/
theorem dnfTrainFromPackedFairBits_probability_withConfidence (n s r k : ℕ) (hr : 0 < r) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (f : Cube (Fin (n+1)) → Bool) (slack : ℕ)
    (confidence : ℝ) (hconfidence : 0 ≤ confidence) (budget : logarithmicBoostConfidenceBudget confidence) :
    let cap := dnfFairTrainingCap n s r k ε slack
    let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
    let labels := rationalBit ∘ f
    confidence*(1-(1/2 : ℝ)^slack) ≤ eventMass (fun bits : Cube (Fin codec.width) =>
      match (dnfTrainFromPackedFairBits(n,s,r,k,ε,cap,f,bits)).value with
      | none => False
      | some model =>
        signedError (realCast labels) (realCast (fun x => (model x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' boundedReadClass (n+1) s r k) + (ε : ℝ)) := by
  let cap := dnfFairTrainingCap n s r k ε slack
  let codec : SerialBitCodec (DNFFairTrainingTape n s r k ε cap) := dnfFairTrainingCodec(n,s,r,k,ε,cap)
  let sampler := dnfFairTrainingSampler(n,s,r,k,ε,cap)
  let run := fun t : RationalDNFTrainingTape n s r k ε => binaryDNFAgnosticWithOracleTransfers(n,s,r,k,ε,f,t)
  let labels := rationalBit ∘ f
  let optimal := sInf (signedError (realCast labels) '' boundedReadClass (n+1) s r k) + (ε : ℝ)
  let good (t : RationalDNFTrainingTape n s r k ε) :=
    signedError (realCast labels) (realCast (rationalDNFPredict n s r k ε labels t)) ≤ optimal
  have hl : IsSigned (realCast labels) := by
    intro x
    cases h : f x <;> simp [labels, rationalBit, h]
  have hIdeal := rationalDNF_agnostic_probability_withConfidence (n := n) (s := s) (k := k) hr
    (by exact_mod_cast hε) (by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hε')
    labels hl confidence budget
  let accept := dnfFairTrainingSuccess n s r k ε cap
  have hn := fairTape_failure_mass (dnfFairTrainingLaw n s r k ε cap) (rationalDNFTrainingLaw n s r k ε)
    sampler accept (dnfFairTrainingTape_expect n s r k ε cap)
  have hb := dnfFairTrainingTape_capped_failure n s r k ε slack
  change (dnfFairTrainingLaw n s r k ε cap).expect (indicator (fun t => sampler t = none)) ≤ _ at hb
  rw [hn] at hb
  have hlower : 1-(1/2 : ℝ)^slack ≤ accept := by linarith
  have ha : 0 ≤ accept := (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))).trans hlower
  have hacc : confidence*(1-(1/2 : ℝ)^slack) ≤
      (dnfFairTrainingLaw n s r k ε cap).expect (fun t => (sampler t).elim 0 (indicator good)) := by
    calc
      _ ≤ confidence*accept := mul_le_mul_of_nonneg_left hlower hconfidence
      _ = accept*confidence := mul_comm _ _
      _ ≤ accept*(rationalDNFTrainingLaw n s r k ε).expect (indicator good) :=
        mul_le_mul_of_nonneg_left hIdeal ha
      _ = _ := (dnfFairTrainingTape_success_expect n s r k ε cap (indicator good)).symm
  have hEq := dnfFairTraining_exp_on_serial_bits n s r k ε cap codec.equiv
    (fun t => (sampler t).elim 0 (indicator good))
  dsimp only
  simp only [Nat.cast_one]
  refine (hacc.trans_eq hEq.symm).trans_eq ?_
  unfold eventMass
  apply congrArg average
  funext bits
  change (sampler (codec.equiv.symm bits)).elim 0 (indicator good) =
    indicator (fun b =>
      match (binaryTrainFromSerialTape codec.equiv (trainAcceptedSource sampler run) b).value with
      | none => False
      | some model => signedError (realCast labels) (realCast (fun x => (model x).value.interpret)) ≤ optimal) bits
  have heq :
      (binaryTrainFromSerialTape codec.equiv (trainAcceptedSource sampler run) bits).value =
        (sampler (codec.equiv.symm bits)).map (fun t => (run t).value) := by
    rw [binaryTrainFromSerialTape_load]
    exact trainAcceptedSource_value sampler run (codec.equiv.symm bits)
  cases h : sampler (codec.equiv.symm bits) with
  | none =>
    have hi : (binaryTrainFromSerialTape codec.equiv (trainAcceptedSource sampler run) bits).value = none := by
      simpa only [h, Option.map_none] using heq
    simp [indicator, hi]
  | some tape =>
    have hi : (binaryTrainFromSerialTape codec.equiv (trainAcceptedSource sampler run) bits).value =
        some (run tape).value := by simpa only [h, Option.map_some] using heq
    have hr := (binaryDNFAgnosticWithOracleTransfers_spec n s r k hε hε' f tape).2
    have hy : (fun x => ((run tape).value x).value.interpret) = rationalDNFPredict n s r k ε labels tape := by
      funext y
      exact (hr y).2.1
    simp [indicator, hi, good, hy]

theorem dnfTrainFromPackedFairBits_probability (n s r k : ℕ) (hr : 0 < r) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (f : Cube (Fin (n+1)) → Bool) (slack : ℕ) :
    let cap := dnfFairTrainingCap n s r k ε slack
    let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
    let labels := rationalBit ∘ f
    (2/3 : ℝ)*(1-(1/2 : ℝ)^slack) ≤ eventMass (fun bits : Cube (Fin codec.width) =>
      match (dnfTrainFromPackedFairBits(n,s,r,k,ε,cap,f,bits)).value with
      | none => False
      | some model =>
        signedError (realCast labels) (realCast (fun x => (model x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' boundedReadClass (n+1) s r k) + (ε : ℝ)) :=
  dnfTrainFromPackedFairBits_probability_withConfidence n s r k hr hε hε' f slack
    (2/3) (by norm_num) logarithmicBoostConfidence_two_thirds

end LeanPapers.LowRankCuts



