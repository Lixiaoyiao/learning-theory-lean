import LeanPapers.LowRankCuts.BinarySpectralBoostReady

/-! End-to-end Boolean arithmetic replay of spectral boosting on a fixed tape. -/

namespace LeanPapers.LowRankCuts

def binarySpectralPredict (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (f : Cube (Fin (n + 1)) → Bool) (cfg : RationalBoostParameters) (M : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) M) :=
  let w := binarySpectralBoostWidth n R ε cfg M
  binaryBoostPredict cfg (binarySpectralWeakModel n R ε order) (BinaryFraction.encodeRat w cfg.step)
    (BinaryFraction.encodeRat w ∘ rationalBit ∘ f) M draws

private def spectralBinaryInvariant {w : ℕ} (n R : ℕ) (ε : ℚ) (cfg : RationalBoostParameters)
    (M : ℕ) (η : BinaryFraction w) (k : ℕ) (s : BinaryBoostState (Cube (Fin (n + 1))) w) : Prop :=
  let p := spectralBoostWordBits n R ε cfg M
  let G := binarySpectralBoostEvaluationBound n R ε w
  let L := spectralBoostGrowthBits n R ε cfg
  s.program.length ≤ min k M ∧
    (∀ move ∈ s.program, move.Fits p G) ∧
    (∀ suffix, suffix <:+ s.program → ∀ x,
      RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x)) ∧
    ∃ e : ℤ, 0 < e ∧ e ≤ (2 : ℤ) ^ (k * L) ∧
      ∀ x, ClearsDenominator e (evaluateRationalScore cfg.step s.erase.program x)

private theorem rationalBoostScore_fits {Ω : Type*} (η : ℚ) (program : List (RationalScoreMove Ω))
    (x : Ω) {E : ℤ} (hE : 0 < E) {Q p : ℕ} (hcap : E ≤ (2 : ℤ) ^ Q)
    (hclear : ClearsDenominator E (evaluateRationalScore η program x)) (hsize : Q + 1 ≤ p) :
    RationalWordFits p (evaluateRationalScore η program x) := by
  have hmag : |evaluateRationalScore η program x| ≤ (2 : ℚ) ^ (0 : ℕ) := by
    simpa only [pow_zero] using evaluateRationalScore_abs_le_one η program x
  exact (rationalEncodingBound_of_common_den hE hcap hclear hmag).wordFits_of_le hsize
    (by simpa only [Nat.add_zero] using hsize)

private theorem spectralBinaryInvariant_next {n R M w : ℕ} {ε : ℚ} (cfg : RationalBoostParameters)
    (order : Equiv.Perm (Fin (n + 1))) (η : BinaryFraction w) (hηe : η.interpret = cfg.step)
    (labels : Cube (Fin (n + 1)) → BinaryFraction w)
    (hf₀ : ∀ x, (labels x).interpret = 1 ∨ (labels x).interpret = -1)
    (k : ℕ) (hk : k < M) (s : BinaryBoostState (Cube (Fin (n + 1))) w)
    (d : RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg)
    (hs : spectralBinaryInvariant n R ε cfg M η k s)
    (hready : s.stopped = false → BinaryBoostReady cfg (binarySpectralWeakModel n R ε order)
      (rationalSpectralWeak n R ε order) η labels s d (spectralBoostWordBits n R ε cfg M)
      (spectralBoostValidationBits n R ε cfg M) (binarySpectralBoostWeakTrainingBound n R ε M w)
      (binarySpectralBoostEvaluationBound n R ε w)) :
    spectralBinaryInvariant n R ε cfg M η (k + 1)
      (binaryBoostStep cfg (binarySpectralWeakModel n R ε order) η labels s d).value := by
  let Ω := Cube (Fin (n + 1))
  let weak := binarySpectralWeakModel (w := w) n R ε order
  let weak₀ := rationalSpectralWeak n R ε order
  let label := labels
  let p := spectralBoostWordBits n R ε cfg M
  let G := binarySpectralBoostEvaluationBound n R ε w
  let L := spectralBoostGrowthBits n R ε cfg
  let f₀ := fun x => (labels x).interpret
  let currentScore (s : BinaryBoostState (Cube (Fin (n + 1))) w) :=
    evaluateRationalScore cfg.step s.erase.program
  have hf : (fun x => (label x).interpret) = f₀ := rfl
  let next := (binaryBoostStep cfg weak η label s d).value
  obtain ⟨he, _⟩ := binaryBoostStep_spec cfg weak weak₀ η label s d hready
  obtain hp' | ⟨move, hp', hm⟩ := binaryBoostStep_program cfg weak weak₀ η label s d hready
  · obtain ⟨hlen, hm, hscore, e, he, hec, hclear⟩ := hs
    refine ⟨?_, ?_, ?_, e, he, ?_, ?_⟩
    · change next.program.length ≤ _
      rw [hp']
      exact hlen.trans (min_le_min_right _ (Nat.le_succ _))
    · change ∀ m ∈ next.program, m.Fits p G
      rw [hp']
      exact hm
    · change ∀ suffix, suffix <:+ next.program → ∀ x,
        RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x)
      rw [hp']
      exact hscore
    · exact hec.trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right L (Nat.le_succ _)))
    · intro x
      change ClearsDenominator e (evaluateRationalScore cfg.step (next.program.map BinaryScoreMove.erase) x)
      rw [hp']
      exact hclear x
  · obtain ⟨hlen, hmem, hscore, e, hep, hec, hclear⟩ := hs
    have hEq : next.erase = rationalBoostStep cfg weak₀ f₀ s.erase d := by simpa only [next, hf] using he
    obtain ⟨E, hE, hEc, hEc'⟩ := spectralBoostStep_den ε order cfg f₀ hf₀ s.erase d hep hec hclear
    have hEcap : E ≤ (2 : ℤ) ^ ((k + 1) * L) := by simpa only [Nat.succ_mul, L] using hEc
    have hclear' (x : Ω) : ClearsDenominator E (currentScore next x) := by
      unfold currentScore
      rw [hEq]
      exact hEc' x
    have hfit (x : Ω) : RationalWordFits p (evaluateRationalScore η.interpret
        (next.program.map BinaryScoreMove.erase) x) := by
      have hEc'' := hEcap.trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right L hk))
      have hp' : M * L + 1 ≤ p := calc
        M * L + 1 ≤ M * L + 3 := Nat.add_le_add_left (by decide) _
        _ ≤ (M * L + L) + 3 := Nat.add_le_add_right (Nat.le_add_right _ _) _
      rw [show η.interpret = cfg.step from hηe]
      exact rationalBoostScore_fits cfg.step next.erase.program x hE hEc'' (hclear' x) hp'
    refine ⟨?_, ?_, ?_, E, hE, hEcap, hclear'⟩
    · change next.program.length ≤ _
      rw [hp', List.length_cons]
      exact le_min (Nat.add_le_add_right (hlen.trans (Nat.min_le_left _ _)) _)
        (Nat.add_le_add_right (hlen.trans (Nat.min_le_left _ _)) _ |>.trans hk)
    · intro m h
      change m ∈ next.program at h
      rw [hp'] at h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hm
      · exact hmem m hh
    · intro suffix h x
      change suffix <:+ next.program at h
      rw [hp', List.suffix_cons_iff] at h
      rcases h with hh | hh
      · rw [hh, ← hp']
        exact hfit x
      · exact hscore suffix hh x

set_option maxHeartbeats 1200000 in
theorem binarySpectralPredict_width_spec {w : ℕ} (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (f : Cube (Fin (n + 1)) → Bool) (cfg : RationalBoostParameters) (M : ℕ)
    (hsmall : |cfg.step| ≤ 1) (hblock : 0 < cfg.blockSize)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) M)
    (hwidth : binarySpectralBoostWidth n R ε cfg M ≤ w) :
    let G := binarySpectralBoostEvaluationBound n R ε w
    let B := binarySpectralBoostWeakTrainingBound n R ε M w
    let model := binaryBoostPredict cfg (binarySpectralWeakModel (w := w) n R ε order)
      (BinaryFraction.encodeRat w cfg.step) (BinaryFraction.encodeRat w ∘ rationalBit ∘ f) M draws
    model.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
      ∀ x, (model.value x).value.Valid ∧
        (model.value x).value.interpret = rationalSpectralPredict n R ε order (rationalBit ∘ f) cfg M draws x ∧
        (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 := by
  let Ω := Cube (Fin (n + 1))
  let G := binarySpectralBoostEvaluationBound n R ε w
  let B := binarySpectralBoostWeakTrainingBound n R ε M w
  let p := spectralBoostWordBits n R ε cfg M
  let q := spectralBoostValidationBits n R ε cfg M
  let L := spectralBoostGrowthBits n R ε cfg
  let η := BinaryFraction.encodeRat w cfg.step
  let f₀ := rationalBit ∘ f
  let label := BinaryFraction.encodeRat w ∘ f₀
  let weak := binarySpectralWeakModel (w := w) n R ε order
  let weak₀ := rationalSpectralWeak n R ε order
  have hw : fractionWidth (fractionWidth p) ≤ w := spectralBoostWidth_update hwidth
  have hp : 2 ≤ p := spectralBoostWordBits_two n R ε cfg M
  have hpw : p ≤ w := by unfold fractionWidth at hw; omega
  have hηfit := spectralBoostStepWordFits n R ε cfg M hsmall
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
  let Inv := spectralBinaryInvariant n R ε cfg M η
  have hinit : Inv 0 ⟨[], false⟩ := by
    refine ⟨by simp, by simp, ?_, 1, by decide, by simp, fun _ => ClearsDenominator.zero 1⟩
    intro xs hx x
    have hzero : RationalWordFits 2 (0 : ℚ) := by unfold RationalWordFits; decide
    simpa only [List.suffix_nil.mp hx, List.map_nil, evaluateRationalScore] using hzero.mono hp
  have hready (k : ℕ) (s : BinaryBoostState Ω w)
      (d : RationalBoostRound Ω (RationalSweepSeed n R ε) cfg) (hk : k < M) (hs : Inv k s) :
      s.stopped = false → BinaryBoostReady cfg weak weak₀ η label s d p q B G := by
    intro _
    obtain ⟨hlen, hm, hscore, e, he, hec, hclear⟩ := hs
    have hec' : e ≤ (2 : ℤ) ^ spectralBoostScoreExponent n R ε cfg M := hec.trans
      (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right L hk.le))
    exact spectralBoostReady cfg order η label s d hwidth hη hηe hsmall hblock
      (fun x => ⟨(hlabel x).1, (hlabel x).2 ▸ hf₀ x⟩) (hlen.trans (Nat.min_le_right _ _)) hm hscore
      he hec' hclear
  have hnext (k : ℕ) (s : BinaryBoostState Ω w)
      (d : RationalBoostRound Ω (RationalSweepSeed n R ε) cfg) (hk : k < M) (hs : Inv k s) :
      Inv (k + 1) (binaryBoostStep cfg weak η label s d).value :=
    spectralBinaryInvariant_next cfg order η hηe label
      (fun x => (hlabel x).2 ▸ hf₀ x) k hk s d hs (hready k s d hk hs)
  have hlength (k : ℕ) (s : BinaryBoostState Ω w) (h : Inv k s) : s.program.length ≤ M :=
    h.1.trans (Nat.min_le_right _ _)
  obtain ⟨hgates, heval⟩ := binaryBoostPredict_spec cfg weak weak₀ η label Inv hinit hready hnext hlength
    (fun _ _ h => h.2.1) (fun _ _ h => h.2.2.1) hη hηe hηp hp hw M draws le_rfl
  refine ⟨hgates, fun x => ?_⟩
  simpa only [rationalSpectralPredict, hf, weak, weak₀, η] using heval x

theorem binarySpectralPredict_spec (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (f : Cube (Fin (n + 1)) → Bool) (cfg : RationalBoostParameters) (M : ℕ)
    (hsmall : |cfg.step| ≤ 1) (hblock : 0 < cfg.blockSize)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) M) :
    let w := binarySpectralBoostWidth n R ε cfg M
    let G := binarySpectralBoostEvaluationBound n R ε w
    let B := binarySpectralBoostWeakTrainingBound n R ε M w
    let model := binarySpectralPredict n R ε order f cfg M draws
    model.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
      ∀ x, (model.value x).value.Valid ∧
        (model.value x).value.interpret = rationalSpectralPredict n R ε order (rationalBit ∘ f) cfg M draws x ∧
        (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 :=
  binarySpectralPredict_width_spec n R ε order f cfg M hsmall hblock draws le_rfl

theorem binaryHalfspaceTraining_probability_and_gates {n : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (order : Equiv.Perm (Fin (n + 1))) (f : Cube (Fin (n + 1)) → Bool) :
    let R := rationalHalfspaceRank (n + 1) ε
    let cfg := rationalTrainingParameters ε
    let M := rationalTrainingRounds ε
    let w := binarySpectralBoostWidth n R ε cfg M
    let B := binarySpectralBoostWeakTrainingBound n R ε M w
    let G := binarySpectralBoostEvaluationBound n R ε w
    let labels := rationalBit ∘ f
    2 / 3 ≤ eventMass (fun draws : RationalTrainingTape n R ε =>
      let model := binarySpectralPredict n R ε order f cfg M draws
      signedError (realCast labels) (realCast (fun x => (model.value x).value.interpret)) ≤
        sInf (signedError (realCast labels) '' halfspaceClass (n + 1)) + (ε : ℝ) ∧
      model.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
      ∀ x, (model.value x).value.Valid ∧
        (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1) := by
  let R := rationalHalfspaceRank (n + 1) ε
  let cfg := rationalTrainingParameters ε
  let M := rationalTrainingRounds ε
  let w := binarySpectralBoostWidth n R ε cfg M
  let B := binarySpectralBoostWeakTrainingBound n R ε M w
  let G := binarySpectralBoostEvaluationBound n R ε w
  let labels := rationalBit ∘ f
  have hsmall : |cfg.step| ≤ 1 := by
    change |(ε / 8) ^ 2 / 2048| ≤ (1 : ℚ)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by norm_num : (0 : ℚ) < 2048), one_mul]
    have hε₀ : 0 ≤ ε / 8 := by positivity
    have hε₁ : ε / 8 ≤ 1 := by linarith
    exact (pow_le_pow_left₀ hε₀ hε₁ 2).trans (by norm_num)
  have hblock : 0 < cfg.blockSize := by
    change 0 < ⌈64 / (rationalAgnosticBoostStep ε / 2) ^ 2⌉₊ + 1
    omega
  let Target (draws : RationalTrainingTape n R ε) :=
    signedError (realCast labels) (realCast (rationalSpectralPredict n R ε order labels cfg M draws)) ≤
      sInf (signedError (realCast labels) '' halfspaceClass (n + 1)) + (ε : ℝ)
  let Verified (draws : RationalTrainingTape n R ε) :=
    let model := binarySpectralPredict n R ε order f cfg M draws
    signedError (realCast labels) (realCast (fun x => (model.value x).value.interpret)) ≤
      sInf (signedError (realCast labels) '' halfspaceClass (n + 1)) + (ε : ℝ) ∧
    model.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
    ∀ x, (model.value x).value.Valid ∧
      (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1
  have hsame : Verified = Target := by
    funext draws
    apply propext
    obtain ⟨hgates, hpred⟩ := binarySpectralPredict_spec n R ε order f cfg M hsmall hblock draws
    have heq : (fun x => ((binarySpectralPredict n R ε order f cfg M draws).value x).value.interpret) =
        rationalSpectralPredict n R ε order labels cfg M draws := funext fun x => (hpred x).2.1
    dsimp only [Verified, Target]
    rw [heq]
    exact and_iff_left ⟨hgates, fun x => ⟨(hpred x).1, (hpred x).2.2⟩⟩
  change 2 / 3 ≤ eventMass Verified
  rw [hsame]
  exact rationalSpectral_halfspaces_probability hε hε' order f

end LeanPapers.LowRankCuts
