import LeanPapers.LowRankCuts.DNFSerialInput
import LeanPapers.LowRankCuts.FairDNFDecodeGates

/-! A packed fair-bit DNF execution charging serial loading, sample decoding,
adaptive membership transfers, and the learner's Boolean arithmetic. -/

namespace LeanPapers.LowRankCuts

def trainAfterCostedDecode {A T P : Type*} (sampler : A → BinaryWork (Option T)) (train : T → BinaryWork P)
    (source : A) : BinaryWork (Option P) :=
  let decoded := sampler source
  match decoded.value with
  | none => ⟨none, decoded.gates⟩
  | some tape =>
    let out := train tape
    ⟨some out.value, decoded.gates + out.gates⟩

private theorem trainAfterCostedDecode_extra {A T P : Type*} (sampler : A → BinaryWork (Option T))
    (base : A → Option T) (train : T → BinaryWork P) (source : A) (B : ℕ)
    (hv : (sampler source).value = base source) (hb : (sampler source).gates ≤ B) :
    BinaryWork.Extra (trainAfterCostedDecode sampler train source) (trainAcceptedSource base train source) B := by
  cases h : base source with
  | none => exact ⟨by simp only [trainAfterCostedDecode, trainAcceptedSource, hv, h],
      by simpa only [trainAfterCostedDecode, trainAcceptedSource, hv, h, Nat.zero_add] using hb⟩
  | some tape =>
    refine ⟨by simp only [trainAfterCostedDecode, trainAcceptedSource, hv, h], ?_⟩
    simp only [trainAfterCostedDecode, trainAcceptedSource, hv, h]
    omega

macro "dnfFullSerialTraining(" n:term "," s:term "," r:term "," k:term "," eps:term "," cap:term ","
    f:term "," bits:term ")" : term =>
  `(let code := (dnfFairTrainingCodec($n,$s,$r,$k,$eps,$cap));
     let decoder := (dnfCostedFairDecoder($n,$s,$r,$k,$eps,$cap));
     binaryTrainFromSerialTape code.equiv (trainAfterCostedDecode decoder.run
       (fun t => binaryDNFAgnosticWithOracleTransfers($n,$s,$r,$k,$eps,$f,t))) ($bits))

set_option maxHeartbeats 850000 in
theorem dnfFullSerialTraining_extra (n s r k : ℕ) (ε : ℚ) (cap : ℕ) (f : Cube (Fin (n+1)) → Bool)
    (bits : Cube (Fin ((dnfFairTrainingCodec(n,s,r,k,ε,cap)).width))) :
    BinaryWork.Extra (dnfFullSerialTraining(n,s,r,k,ε,cap,f,bits))
      (dnfTrainFromPackedFairBits(n,s,r,k,ε,cap,f,bits)) (16*dnfFairTrainingBits n s r k ε cap) := by
  let code : SerialBitCodec (DNFFairTrainingTape n s r k ε cap) := dnfFairTrainingCodec(n,s,r,k,ε,cap)
  let decoder := dnfCostedFairDecoder(n,s,r,k,ε,cap)
  let sampler := dnfFairTrainingSampler(n,s,r,k,ε,cap)
  let train := fun t : RationalDNFTrainingTape n s r k ε => binaryDNFAgnosticWithOracleTransfers(n,s,r,k,ε,f,t)
  change BinaryWork.Extra
    (binaryTrainFromSerialTape code.equiv (trainAfterCostedDecode decoder.run train) bits)
    (binaryTrainFromSerialTape code.equiv (trainAcceptedSource sampler train) bits) _
  rw [binaryTrainFromSerialTape_load, binaryTrainFromSerialTape_load]
  have h := dnfCostedFairDecoder_spec n s r k ε cap (code.equiv.symm bits)
  have he := trainAfterCostedDecode_extra decoder.run sampler train (code.equiv.symm bits) _ h.1 h.2
  exact ⟨he.value, (Nat.add_le_add_left he.cost _).trans_eq (by ring)⟩

private theorem absorb_sampler_cost {b g p cb cg : ℕ} (hp : 1 ≤ p)
    (hb : b ≤ 2^(cb*p)) (hg : g ≤ 2^(cg*p)) :
    g + 16*b ≤ 2^((cb+cg+5)*p) := by
  let d := (cb+cg)*p
  have hB := hb.trans (Nat.pow_le_pow_right (by decide) (show cb*p ≤ d by unfold d; rw [Nat.add_mul]; omega))
  have hG := hg.trans (Nat.pow_le_pow_right (by decide) (show cg*p ≤ d by unfold d; rw [Nat.add_mul]; omega))
  have h1 : g+16*b ≤ 2^d*17 := by omega
  have h2 : (17:ℕ) ≤ 2^(5*p) :=
    (by decide : (17:ℕ) ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact h1.trans ((Nat.mul_le_mul_left (2^d) h2).trans_eq (by rw [← pow_add, Nat.add_mul]))

set_option maxHeartbeats 850000 in
theorem dnfFullSerialTraining_quasipolynomial (r slack : ℕ) : ∃ c : ℕ,
    ∀ (n s k : ℕ) (ε : ℚ) (hε : 0 < ε) (_ : ε < 1/2) (f : Cube (Fin (n+1)) → Bool),
      let cap := dnfFairTrainingCap n s r k ε slack
      let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
      let x : DNFResourceInput := ⟨n+1, s, k, ε/8, by positivity⟩
      ∀ bits : Cube (Fin codec.width), (dnfFullSerialTraining(n,s,r,k,ε,cap,f,bits)).gates ≤
        2^(c*dnfBinaryScale x) := by
  obtain ⟨cb,hb⟩ := dnfFairTrainingBits_quasipolynomial r slack
  obtain ⟨cg,hg⟩ := dnfTrainFromPackedFairBits_quasipolynomial r slack
  refine ⟨cb+cg+5, fun n s k ε hε hε' f bits => ?_⟩
  let cap := dnfFairTrainingCap n s r k ε slack
  let x : DNFResourceInput := ⟨n+1, s, k, ε/8, by positivity⟩
  have he := dnfFullSerialTraining_extra n s r k ε cap f bits
  exact he.cost.trans (absorb_sampler_cost (dnfBinaryScale_ge_one x) (hb n s k ε hε)
    (hg n s k ε hε hε' f bits))

set_option maxHeartbeats 850000 in
theorem dnfFullSerialTraining_probability_withConfidence (n s r k : ℕ) (hr : 0 < r) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (f : Cube (Fin (n+1)) → Bool) (slack : ℕ)
    (confidence : ℝ) (hconfidence : 0 ≤ confidence) (budget : logarithmicBoostConfidenceBudget confidence) :
    let cap := dnfFairTrainingCap n s r k ε slack
    let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
    let labels := rationalBit ∘ f
    confidence*(1-(1/2 : ℝ)^slack) ≤ eventMass (fun bits : Cube (Fin codec.width) =>
      match (dnfFullSerialTraining(n,s,r,k,ε,cap,f,bits)).value with
      | none => False
      | some model =>
        signedError (realCast labels) (realCast (fun x => (model x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' boundedReadClass (n+1) s r k) + (ε : ℝ)) := by
  let cap := dnfFairTrainingCap n s r k ε slack
  have hp := dnfTrainFromPackedFairBits_probability_withConfidence n s r k hr hε hε' f slack
    confidence hconfidence budget
  refine hp.trans (eventMass_mono ?_)
  intro bits h
  rw [(dnfFullSerialTraining_extra n s r k ε cap f bits).value]
  exact h

theorem dnfFullSerialTraining_probability (n s r k : ℕ) (hr : 0 < r) {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (f : Cube (Fin (n+1)) → Bool) (slack : ℕ) :
    let cap := dnfFairTrainingCap n s r k ε slack
    let codec := dnfFairTrainingCodec(n,s,r,k,ε,cap)
    let labels := rationalBit ∘ f
    (2/3 : ℝ)*(1-(1/2 : ℝ)^slack) ≤ eventMass (fun bits : Cube (Fin codec.width) =>
      match (dnfFullSerialTraining(n,s,r,k,ε,cap,f,bits)).value with
      | none => False
      | some model =>
        signedError (realCast labels) (realCast (fun x => (model x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' boundedReadClass (n+1) s r k) + (ε : ℝ)) :=
  dnfFullSerialTraining_probability_withConfidence n s r k hr hε hε' f slack
    (2/3) (by norm_num) logarithmicBoostConfidence_two_thirds

end LeanPapers.LowRankCuts
