import LeanPapers.LowRankCuts.BinaryDNFBoostReady
import LeanPapers.LowRankCuts.RationalDNFAgnostic

/-! Binary arithmetic replay of the full rational DNF trainer on a supplied tape. -/

namespace LeanPapers.LowRankCuts

set_option maxHeartbeats 1200000 in
theorem binaryDNFPredict_width_spec {n rank a m b graphSamples w : ℕ} (s r k : ℕ)
    (γ sweepε δ : ℚ) (f : Cube (Fin (n + 1)) → Bool) (cfg : RationalBoostParameters) (M : ℕ)
    (hsmall : |cfg.step| ≤ 1) (hblock : 0 < cfg.blockSize) (hm : 0 < m) (hgr : 0 < graphSamples)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (DNFStageTape n rank a m b graphSamples sweepε) cfg) M)
    (hwidth : binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M ≤ w) :
    let G := binaryDNFBoostEvaluationBound n rank sweepε w
    let B := binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε
    let model := binaryBoostPredict cfg (binaryDNFWeakOracleOn (w := w) s r k γ sweepε δ)
      (BinaryFraction.encodeRat w cfg.step) (BinaryFraction.encodeRat w ∘ rationalBit ∘ f) M draws
    model.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
      ∀ x, (model.value x).value.Valid ∧
        (model.value x).value.interpret = rationalDNFPredictFromTapes s r k γ sweepε δ cfg M (rationalBit ∘ f) draws x ∧
        (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 := by
  let Ω := Cube (Fin (n + 1))
  let Seed := DNFStageTape n rank a m b graphSamples sweepε
  let G := binaryDNFBoostEvaluationBound n rank sweepε w
  let B := binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε
  let p := dnfBoostWordBits n rank sweepε cfg M
  let q := dnfBoostValidationBits n rank sweepε cfg M
  let L := dnfBoostGrowthBits n rank sweepε cfg
  let η := BinaryFraction.encodeRat w cfg.step
  let f₀ := rationalBit ∘ f
  let label := BinaryFraction.encodeRat w ∘ f₀
  let weak : BinaryWeakSearch Ω Seed w := binaryDNFWeakOracleOn s r k γ sweepε δ
  let weak₀ : RationalWeakSearch Ω Seed := rationalDNFWeakOracleOn s r k γ sweepε δ
  have hw : fractionWidth (fractionWidth p) ≤ w := by
    dsimp only [binaryDNFBoostWidth, p] at hwidth ⊢
    omega
  have hp : 2 ≤ p := by unfold p dnfBoostWordBits; omega
  have hpw : p ≤ w := by unfold fractionWidth at hw; omega
  have hηfit := dnfBoostStepWordFits n rank sweepε cfg M hsmall
  obtain ⟨hη, hηe⟩ := BinaryFraction.encodeRat_spec (hηfit.mono hpw)
  have hηp : RationalWordFits p η.interpret := hηe.symm ▸ hηfit
  have hf₀ (x : Ω) : f₀ x = 1 ∨ f₀ x = -1 := by cases h : f x <;> simp [f₀, rationalBit, h]
  have hlabel (x : Ω) : (label x).Valid ∧ (label x).interpret = f₀ x := by
    have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
    apply BinaryFraction.encodeRat_spec
    rcases hf₀ x with hx | hx
    · rw [hx]; exact h₁.mono (hp.trans hpw)
    · rw [hx]; exact h₁.negate_value.mono (hp.trans hpw)
  have hf : (fun x => (label x).interpret) = f₀ := funext fun x => (hlabel x).2
  let Inv : ℕ → BinaryBoostState Ω w → Prop := BinaryBoostDenInvariant cfg η M p G L
  have hinit : Inv 0 ⟨[], false⟩ := BinaryBoostDenInvariant.initial cfg η hp
  have hready (j : ℕ) (s' : BinaryBoostState Ω w) (draw : RationalBoostRound Ω Seed cfg)
      (hj : j < M) (hs : Inv j s') :
      s'.stopped = false → BinaryBoostReady cfg weak weak₀ η label s' draw p q B G := by
    intro _
    obtain ⟨hlen, hmoves, hscore, e, he, hec, hclear⟩ := hs
    have hec' : e ≤ (2 : ℤ) ^ dnfBoostScoreExponent n rank sweepε cfg M := hec.trans
      (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right L hj.le))
    exact dnfBoostReady s r k γ sweepε δ cfg η label s' draw hwidth hη hηe hsmall hblock hm hgr
      (fun x => ⟨(hlabel x).1, (hlabel x).2 ▸ hf₀ x⟩) (hlen.trans (Nat.min_le_right _ _)) hmoves hscore
      he hec' hclear
  have hnext (j : ℕ) (s' : BinaryBoostState Ω w) (draw : RationalBoostRound Ω Seed cfg)
      (hj : j < M) (hs : Inv j s') :
      Inv (j + 1) (binaryBoostStep cfg weak η label s' draw).value := by
    have hp' : M * L + 1 ≤ p := calc
      M * L + 1 ≤ M * L + 3 := Nat.add_le_add_left (by decide) _
      _ ≤ (M * L + L) + 3 := Nat.add_le_add_right (Nat.le_add_right _ _) _
    apply BinaryBoostDenInvariant.advance cfg weak weak₀ η hηe label s' draw hj hp' hs (hready j s' draw hj hs)
    intro e he hec hclear
    rw [hf]
    have hstep := rationalDNFBoostStep_den s r k γ sweepε δ cfg f₀ hf₀ s'.erase draw he hec hclear
    simpa only [Nat.succ_mul, weak₀, L] using hstep
  have hlength (j : ℕ) (s' : BinaryBoostState Ω w) (h : Inv j s') : s'.program.length ≤ M :=
    h.1.trans (Nat.min_le_right _ _)
  obtain ⟨hgates, heval⟩ := binaryBoostPredict_spec cfg weak weak₀ η label Inv hinit hready hnext hlength
    (fun _ _ h => h.2.1) (fun _ _ h => h.2.2.1) hη hηe hηp hp hw M draws le_rfl
  refine ⟨hgates, fun x => ?_⟩
  have h := heval x
  rw [hf] at h
  exact h

def binaryDNFPredictFromTapes {n rank a m b graphSamples : ℕ} (s r k : ℕ) (γ sweepε δ : ℚ)
    (cfg : RationalBoostParameters) (M : ℕ) (f : Cube (Fin (n + 1)) → Bool)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (DNFStageTape n rank a m b graphSamples sweepε) cfg) M) :=
  let w := binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M
  binaryBoostPredict cfg (binaryDNFWeakOracleOn (w := w) s r k γ sweepε δ)
    (BinaryFraction.encodeRat w cfg.step) (BinaryFraction.encodeRat w ∘ rationalBit ∘ f) M draws

theorem binaryDNFPredictFromTapes_spec {n rank a m b graphSamples : ℕ} (s r k : ℕ)
    (γ sweepε δ : ℚ) (cfg : RationalBoostParameters) (M : ℕ) (f : Cube (Fin (n + 1)) → Bool)
    (hsmall : |cfg.step| ≤ 1) (hblock : 0 < cfg.blockSize) (hm : 0 < m) (hgr : 0 < graphSamples)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (DNFStageTape n rank a m b graphSamples sweepε) cfg) M) :
    let w := binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M
    let G := binaryDNFBoostEvaluationBound n rank sweepε w
    let B := binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε
    let model := binaryDNFPredictFromTapes s r k γ sweepε δ cfg M f draws
    model.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
      ∀ x, (model.value x).value.Valid ∧
        (model.value x).value.interpret = rationalDNFPredictFromTapes s r k γ sweepε δ cfg M (rationalBit ∘ f) draws x ∧
        (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 :=
  binaryDNFPredict_width_spec s r k γ sweepε δ f cfg M hsmall hblock hm hgr draws le_rfl

end LeanPapers.LowRankCuts
