import LeanPapers.LowRankCuts.BinaryDNFReadCosts
import LeanPapers.LowRankCuts.PackedHalfspaceInterface

/-! Execute the exact DNF trainer through a bit-string membership interface. -/

namespace LeanPapers.LowRankCuts

/-- One request emits its serialized key and consumes one reply bit. -/
structure BinaryMembershipRequest where
  answer : Bool
  calls : ℕ
  sentBits : ℕ
  receivedBits : ℕ

def binaryMembershipRequest {n : ℕ} (oracle : List Bool → Bool) (x : Cube (Fin n)) :
    BinaryMembershipRequest :=
  let key := List.ofFn x
  ⟨oracle key, 1, key.length, 1⟩

def BinaryMembershipRequest.steps (r : BinaryMembershipRequest) : ℕ :=
  r.calls + r.sentBits + r.receivedBits

theorem binaryMembershipRequest_spec {n : ℕ} (oracle : List Bool → Bool) (x : Cube (Fin n)) :
    binaryMembershipRequest oracle x = ⟨oracle (List.ofFn x), 1, n, 1⟩ := by
  simp only [binaryMembershipRequest, List.length_ofFn]

def cubeMembershipPort {n : ℕ} (f : Cube (Fin n) → Bool) (key : List Bool) : Bool :=
  f (fun i => (serialBitRead i key).value)

theorem cubeMembershipPort_agrees {n : ℕ} (f : Cube (Fin n) → Bool) (x : Cube (Fin n)) :
    cubeMembershipPort f (List.ofFn x) = f x := by
  apply congrArg f
  funext i
  exact congrArg SerialBitRead.value (serialInputBit_spec x i)

def binaryMembershipScore {n : ℕ} (w : ℕ) (oracle : List Bool → Bool)
    (x : Cube (Fin n)) : BinaryWork (BinaryFraction w) :=
  let request := binaryMembershipRequest oracle x
  ⟨BinaryFraction.encodeRat w (rationalBit request.answer), request.steps⟩

theorem binaryMembershipScore_steps {n : ℕ} (w : ℕ) (oracle : List Bool → Bool) (x : Cube (Fin n)) :
    (binaryMembershipScore w oracle x).gates = n+2 := by
  rw [binaryMembershipScore, binaryMembershipRequest_spec]
  change 1+n+1 = n+2
  omega

def binaryDNFPredictWithOracleTransfers {n rank a m b graphSamples : ℕ} (s r k : ℕ) (γ sweepε δ : ℚ)
    (cfg : RationalBoostParameters) (M : ℕ) (oracle : List Bool → Bool)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (DNFStageTape n rank a m b graphSamples sweepε) cfg) M) :=
  let w := binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M
  binaryBoostPredictWithReads cfg (binaryDNFWeakOracleOn (w := w) s r k γ sweepε δ)
    (BinaryFraction.encodeRat w cfg.step) (binaryMembershipScore w oracle) M draws

def binaryDNFOracleTransfersBound (n rank a m b graphSamples M : ℕ) (sweepε : ℚ)
    (cfg : RationalBoostParameters) : ℕ :=
  M * (binaryBoostLabelReadBudget cfg (binaryDNFWeakLabelReads n rank a m b graphSamples sweepε) * (n+3))

theorem binaryDNFPredictWithOracleTransfers_extra {n rank a m b graphSamples : ℕ} (s r k : ℕ)
    (γ sweepε δ : ℚ) (cfg : RationalBoostParameters) (M : ℕ) (f : Cube (Fin (n+1)) → Bool)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (DNFStageTape n rank a m b graphSamples sweepε) cfg) M) :
    BinaryWork.Extra (binaryDNFPredictWithOracleTransfers s r k γ sweepε δ cfg M (cubeMembershipPort f) draws)
      (binaryDNFPredictFromTapes s r k γ sweepε δ cfg M f draws)
      (binaryDNFOracleTransfersBound n rank a m b graphSamples M sweepε cfg) := by
  let w := binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M
  let weak : BinaryWeakSearch (Cube (Fin (n+1))) (DNFStageTape n rank a m b graphSamples sweepε) w :=
    binaryDNFWeakOracleOn s r k γ sweepε δ
  let read : Cube (Fin (n+1)) → BinaryWork (BinaryFraction w) := binaryMembershipScore w (cubeMembershipPort f)
  have hr : ∀ x, (read x).gates ≤ n+3 := fun x => (binaryMembershipScore_steps w (cubeMembershipPort f) x).le
  have h := binaryBoostPredictWithReads_extra cfg weak (fun _ _ h t =>
    binaryDNFWeakOracle_read_extra s r k γ sweepε δ h t) (BinaryFraction.encodeRat w cfg.step) read hr M draws
  have he : (fun x => (read x).value) = BinaryFraction.encodeRat w ∘ rationalBit ∘ f := by
    funext x
    change BinaryFraction.encodeRat w (rationalBit (cubeMembershipPort f (List.ofFn x))) =
      BinaryFraction.encodeRat w (rationalBit (f x))
    rw [cubeMembershipPort_agrees]
  rw [he] at h
  exact h

/-- The counter includes the binary arithmetic and every executed label transfer. -/
theorem binaryDNFPredictWithOracleTransfers_spec {n rank a m b graphSamples : ℕ} (s r k : ℕ)
    (γ sweepε δ : ℚ) (cfg : RationalBoostParameters) (M : ℕ) (f : Cube (Fin (n+1)) → Bool)
    (hsmall : |cfg.step| ≤ 1) (hblock : 0 < cfg.blockSize) (hm : 0 < m) (hgr : 0 < graphSamples)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (DNFStageTape n rank a m b graphSamples sweepε) cfg) M) :
    let w := binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M
    let G := binaryDNFBoostEvaluationBound n rank sweepε w
    let B := binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε
    let out := binaryDNFPredictWithOracleTransfers s r k γ sweepε δ cfg M (cubeMembershipPort f) draws
    out.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G +
        binaryDNFOracleTransfersBound n rank a m b graphSamples M sweepε cfg ∧
      ∀ x, (out.value x).value.Valid ∧
        (out.value x).value.interpret = rationalDNFPredictFromTapes s r k γ sweepε δ cfg M (rationalBit ∘ f) draws x ∧
        (out.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 := by
  obtain ⟨hc, hp⟩ := binaryDNFPredictFromTapes_spec s r k γ sweepε δ cfg M f hsmall hblock hm hgr draws
  have hprofile := binaryDNFPredictWithOracleTransfers_extra s r k γ sweepε δ cfg M f draws
  refine ⟨hprofile.cost.trans (Nat.add_le_add_right hc _), ?_⟩
  intro x
  rw [hprofile.value]
  exact hp x

end LeanPapers.LowRankCuts

