import LeanPapers.LowRankCuts.BinaryDNFBoostInvariant

/-! Arithmetic admissibility of each actual DNF boosting round. -/

namespace LeanPapers.LowRankCuts

private theorem dnfSampleValue_mem {Ω X : Type*} (f : X → Ω) (a : ℕ) (tape : Samples X a)
    (y : Ω) (hy : y ∈ sampleValues f a tape) :
    ∃ x, f x = y := by
  induction a with
  | zero => simp [sampleValues] at hy
  | succ a ih =>
    change y ∈ f tape.1 :: sampleValues f a tape.2 at hy
    rcases List.mem_cons.mp hy with h | h
    · exact ⟨tape.1, h.symm⟩
    · exact ih tape.2 h

private theorem dnfBoostValidation_clears {n rank a m b graphSamples M : ℕ} (s r k : ℕ)
    (γ sweepε δ : ℚ) (cfg : RationalBoostParameters) (score g₀ : Cube (Fin (n + 1)) → ℚ)
    (draw : Samples (DNFStageTape n rank a m b graphSamples sweepε) cfg.weakCalls)
    (move : RationalScoreMove (Cube (Fin (n + 1)))) {e : ℤ} (he : 0 < e)
    (hcap : e ≤ (2 : ℤ) ^ dnfBoostScoreExponent n rank sweepε cfg M)
    (hgc : ∀ x, ClearsDenominator (e * 2) (g₀ x)) (hgmag : ∀ x, |g₀ x| ≤ 1)
    (hmem : move ∈ rationalBoostCandidates cfg (rationalDNFWeakOracleOn s r k γ sweepε δ) g₀ draw) :
    ∃ D : ℤ, 0 < D ∧ D ≤ (2 : ℤ) ^ dnfBoostValidationBits n rank sweepε cfg M ∧ ∀ x,
      ClearsDenominator D (g₀ x * move.direction score x) ∧ |g₀ x * move.direction score x| ≤ 1 := by
  let W := rationalWeakDenFactorBound n rank sweepε
  let Z := dnfBoostScoreExponent n rank sweepε cfg M
  let F := spectralWeakFactorBits n rank sweepε
  have hW : W ≤ (2 : ℤ) ^ F := rationalWeakDenFactorBound_bits n rank sweepε
  have hrc : e * 2 ≤ (2 : ℤ) ^ (Z + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hcap (by decide)
  unfold rationalBoostCandidates at hmem
  obtain ⟨t, ht, htc, hdir, hmag⟩ :
      ∃ t : ℤ, 0 < t ∧ t ≤ W ∧ (∀ x, ClearsDenominator (e * t) (move.direction score x)) ∧
        (∀ x, |move.direction score x| ≤ 1) := by
    rcases List.mem_cons.mp hmem with hc | hc
    · have hW' : 1 ≤ W := by have : 0 < W := rationalWeakDenFactorBound_pos n rank sweepε; omega
      refine ⟨1, by decide, hW', ?_, ?_⟩
      · intro x
        rw [hc]
        change ClearsDenominator (e * 1) (-(if 0 ≤ score x then (1 : ℚ) else -1))
        split
        · exact (ClearsDenominator.one _).neg
        · simpa only [neg_neg] using ClearsDenominator.one (e * 1)
      · intro x
        rw [hc]
        change |-(if 0 ≤ score x then (1 : ℚ) else -1)| ≤ 1
        split <;> norm_num
    · obtain ⟨g, hgm, hge⟩ := List.mem_map.mp hc
      obtain ⟨seed, rfl⟩ := dnfSampleValue_mem (rationalDNFWeakOracleOn s r k γ sweepε δ g₀) cfg.weakCalls draw g hgm
      obtain ⟨t, ht, htc, hdir⟩ := rationalDNFScoreFromTapes_relative_den s r k γ sweepε δ g₀
        seed.1 seed.2.1 seed.2.2 e hgc
      rw [← hge]
      exact ⟨t, ht, htc, hdir, rationalDNFWeakOracleOn_abs_le_one s r k γ sweepε δ g₀ seed⟩
  refine ⟨(e * 2) * (e * t), by positivity, ?_, fun x => ?_⟩
  · change (e * 2) * (e * t) ≤ (2 : ℤ) ^ (2 * Z + F + 1)
    rw [show 2 * Z + F + 1 = (Z + 1) + (Z + F) by omega, pow_add, pow_add (2 : ℤ) Z F]
    exact mul_le_mul hrc (mul_le_mul hcap (htc.trans hW) ht.le (by positivity)) (by positivity) (by positivity)
  · refine ⟨(hgc x).mul (hdir x), ?_⟩
    rw [abs_mul, ← one_mul (1 : ℚ)]
    exact mul_le_mul (hgmag x) (hmag x) (abs_nonneg _) (by decide)

private theorem rationalDNFWeak_fits_of_caps {n rank a m b graphSamples : ℕ}
    (s r k : ℕ) (γ sweepε δ : ℚ) (g₀ : Cube (Fin (n + 1)) → ℚ)
    (seed : DNFStageTape n rank a m b graphSamples sweepε) {e : ℤ} (he : 0 < e) {Z F p : ℕ}
    (hcap : e ≤ (2 : ℤ) ^ Z) (hfactor : rationalWeakDenFactorBound n rank sweepε ≤ (2 : ℤ) ^ F)
    (hp : Z + F + 1 ≤ p) (hgc : ∀ x, ClearsDenominator (e * 2) (g₀ x))
    (x : Cube (Fin (n + 1))) : RationalWordFits p (rationalDNFWeakOracleOn s r k γ sweepε δ g₀ seed x) := by
  obtain ⟨d', hd', hd'c, hdc⟩ := rationalDNFScoreFromTapes_relative_den s r k γ sweepε δ g₀
    seed.1 seed.2.1 seed.2.2 e hgc
  have hcoef : e * d' ≤ (2 : ℤ) ^ (Z + F) := calc
    e * d' ≤ (2 : ℤ) ^ Z * (2 : ℤ) ^ F :=
      mul_le_mul hcap (hd'c.trans hfactor) hd'.le (pow_nonneg (by decide) _)
    _ = _ := (pow_add _ _ _).symm
  have hm : |rationalDNFWeakOracleOn s r k γ sweepε δ g₀ seed x| ≤ (2 : ℚ) ^ (0 : ℕ) := by
    simpa only [pow_zero] using rationalDNFWeakOracleOn_abs_le_one s r k γ sweepε δ g₀ seed x
  have hb := rationalEncodingBound_of_common_den (mul_pos he hd') hcoef (hdc x) hm
  exact hb.wordFits_of_le hp (by simpa only [Nat.add_zero] using hp)

private theorem dnfBoostWeak_trained {n rank a m b graphSamples M w : ℕ}
    (s r k : ℕ) (γ sweepε δ : ℚ) (cfg : RationalBoostParameters)
    (residual : BinaryWeakModel (Cube (Fin (n + 1))) w)
    (g₀ : Cube (Fin (n + 1)) → ℚ) (seed : DNFStageTape n rank a m b graphSamples sweepε)
    (hw : binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M ≤ w)
    (hm : 0 < m) (hgr : 0 < graphSamples)
    {e : ℤ} (he : 0 < e) (hcap : e ≤ (2 : ℤ) ^ dnfBoostScoreExponent n rank sweepε cfg M)
    (hgc : ∀ x, ClearsDenominator (e * 2) (g₀ x)) (hgmag : ∀ x, |g₀ x| ≤ 1)
    (hres : ∀ x, (residual x).value.Valid ∧ residual.erase x = g₀ x ∧
      (residual x).gates ≤ M * binaryScoreMoveGateBound w (binaryDNFBoostEvaluationBound n rank sweepε w) +
        2 * registerOperationGateBound w) :
    ∃ out, (binaryDNFWeakOracleOn s r k γ sweepε δ residual seed).value = some out ∧
      (binaryDNFWeakOracleOn s r k γ sweepε δ residual seed).gates ≤
        binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε ∧
      ∀ x, (out x).value.Valid ∧ (out x).value.interpret = rationalDNFWeakOracleOn s r k γ sweepε δ g₀ seed x ∧
        RationalWordFits (dnfBoostWordBits n rank sweepε cfg M) (out x).value.interpret ∧
        (out x).gates ≤ binaryDNFBoostEvaluationBound n rank sweepε w := by
  let out := binaryDNFScoreFromTapes s r k γ sweepε δ residual seed.1 seed.2.1 seed.2.2
  obtain ⟨hη, hτ⟩ := rationalCommonDNFGraphParams_wordFits (n + 1) s r k (rationalWordBits_spec γ)
  have hstage : binaryDNFStageWidth n rank m graphSamples (dnfBoostScoreExponent n rank sweepε cfg M)
      (rationalCommonDNFGraphParamBits (n + 1) s r k γ (rationalWordBits γ)) (rationalWordBits (3 * δ / 4)) sweepε ≤ w :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hw)
  obtain ⟨ho, hg, hv⟩ := binaryDNFScoreFromTapes_spec s r k γ sweepε δ residual g₀ hres hgmag
    seed.1 seed.2.1 seed.2.2 hgr hm he hcap hgc hη hτ (rationalWordBits_spec (3 * δ / 4)) hstage
  let Z := dnfBoostScoreExponent n rank sweepε cfg M
  let F := spectralWeakFactorBits n rank sweepε
  have hp : Z + F + 1 ≤ dnfBoostWordBits n rank sweepε cfg M :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.le_add_left F (unsignedBits cfg.step.den)) Z)
      (show 1 ≤ (3 : ℕ) by decide)
  refine ⟨out.value, rfl, hg, fun x => ⟨(hv x).1, congrFun ho x, ?_, (hv x).2⟩⟩
  change RationalWordFits (dnfBoostWordBits n rank sweepε cfg M) (out.value.erase x)
  rw [show out.value.erase = _ from ho]
  exact rationalDNFWeak_fits_of_caps s r k γ sweepε δ g₀ seed he hcap (rationalWeakDenFactorBound_bits n rank sweepε) hp hgc x

theorem dnfBoostReady {n rank a m b graphSamples M w : ℕ} (s r k : ℕ) (γ sweepε δ : ℚ)
    (cfg : RationalBoostParameters) (η : BinaryFraction w) (f : Cube (Fin (n + 1)) → BinaryFraction w)
    (st : BinaryBoostState (Cube (Fin (n + 1))) w)
    (d : RationalBoostRound (Cube (Fin (n + 1))) (DNFStageTape n rank a m b graphSamples sweepε) cfg)
    (hw : binaryDNFBoostWidth n rank m graphSamples s r k γ sweepε δ cfg M ≤ w)
    (hη : η.Valid) (hηe : η.interpret = cfg.step) (hηsmall : |cfg.step| ≤ 1) (hb : 0 < cfg.blockSize)
    (hm : 0 < m) (hgr : 0 < graphSamples)
    (hf : ∀ x, (f x).Valid ∧ ((f x).interpret = 1 ∨ (f x).interpret = -1)) (hlen : st.program.length ≤ M)
    (hmoves : ∀ m ∈ st.program, m.Fits (dnfBoostWordBits n rank sweepε cfg M)
      (binaryDNFBoostEvaluationBound n rank sweepε w))
    (hscores : ∀ suffix, suffix <:+ st.program → ∀ x,
      RationalWordFits (dnfBoostWordBits n rank sweepε cfg M)
        (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x))
    {e : ℤ} (he : 0 < e) (hcap : e ≤ (2 : ℤ) ^ dnfBoostScoreExponent n rank sweepε cfg M)
    (ha : ∀ x, ClearsDenominator e (evaluateRationalScore cfg.step st.erase.program x)) :
    BinaryBoostReady cfg (binaryDNFWeakOracleOn s r k γ sweepε δ) (rationalDNFWeakOracleOn s r k γ sweepε δ)
      η f st d (dnfBoostWordBits n rank sweepε cfg M) (dnfBoostValidationBits n rank sweepε cfg M)
      (binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε) (binaryDNFBoostEvaluationBound n rank sweepε w) := by
  let p := dnfBoostWordBits n rank sweepε cfg M
  let B := binaryDNFBoostWeakTrainingBound n rank a m b graphSamples M w sweepε
  let G := binaryDNFBoostEvaluationBound n rank sweepε w
  let weak := binaryDNFWeakOracleOn (w := w) (n := n) (rank := rank) (a := a) (m := m) (b := b)
    (graphSamples := graphSamples) s r k γ sweepε δ
  let weak₀ := rationalDNFWeakOracleOn (n := n) (rank := rank) (a := a) (m := m) (b := b)
    (graphSamples := graphSamples) s r k γ sweepε δ
  let score := evaluateRationalScore cfg.step st.erase.program
  let g₀ := rationalResidual (fun x => (f x).interpret) score
  let residual := binaryBoostResidual η st.program f
  have hwp : fractionWidth (fractionWidth p) ≤ w := by dsimp only [binaryDNFBoostWidth, p] at hw ⊢; omega
  have hp : 2 ≤ p := by unfold p dnfBoostWordBits; omega
  have hηp : RationalWordFits p η.interpret := hηe.symm ▸ dnfBoostStepWordFits n rank sweepε cfg M hηsmall
  have hwv : dnfBoostValidationBits n rank sweepε cfg M + unsignedBits cfg.blockSize + 1 ≤ w := by
    dsimp only [binaryDNFBoostWidth] at hw
    omega
  have hf1 : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  have hlabels (x : Cube (Fin (n + 1))) : (f x).Valid ∧ RationalWordFits p (f x).interpret := by
    refine ⟨(hf x).1, ?_⟩
    rcases (hf x).2 with hx | hx
    · exact hx ▸ hf1.mono hp
    · exact hx ▸ hf1.negate_value.mono hp
  have hfmag (x : Cube (Fin (n + 1))) : |(f x).interpret| ≤ 1 := by
    rcases (hf x).2 with hx | hx <;> rw [hx] <;> norm_num
  have hgc (x : Cube (Fin (n + 1))) : ClearsDenominator (e * 2) (g₀ x) := by
    have hf' : ClearsDenominator e (f x).interpret := by
      rcases (hf x).2 with hh | hh
      · exact hh ▸ ClearsDenominator.one e
      · exact hh ▸ (ClearsDenominator.one e).neg
    change ClearsDenominator (e * 2) (((f x).interpret - score x) / 2)
    rw [sub_eq_add_neg]
    exact (hf'.add (ha x).neg).div_int 2
  have hgmag (x : Cube (Fin (n + 1))) : |g₀ x| ≤ 1 :=
    rationalResidual_abs_le_one _ _ x (hfmag x) (evaluateRationalScore_abs_le_one _ _ x)
  have hres (x : Cube (Fin (n + 1))) :
      (residual x).value.Valid ∧ BinaryWeakModel.erase residual x = g₀ x ∧
        (residual x).gates ≤ M * binaryScoreMoveGateBound w G + 2 * registerOperationGateBound w := by
    obtain ⟨hv, he', hgr⟩ := binaryBoostResidual_spec η hη hηp hp hwp st.program hmoves hscores
      f x (hlabels x).1 (hlabels x).2
    rw [hηe] at he'
    exact ⟨hv, he', hgr.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _)⟩
  have htrain (seed : DNFStageTape n rank a m b graphSamples sweepε) :=
    dnfBoostWeak_trained s r k γ sweepε δ cfg residual g₀ seed hw hm hgr he hcap hgc hgmag hres
  refine ⟨hη, hηe, hηp, hp, hwp, hwv, hb, hlabels, hmoves, hscores, htrain, ?_⟩
  rw [hηe]
  dsimp only
  intro m hv
  obtain ⟨hmap, _, _, _⟩ := binaryBoostCandidates_spec weak (weak₀ g₀) residual cfg.weakCalls d.1 p B G htrain
  have hmem : m.erase ∈ ((binaryBoostCandidates weak residual cfg.weakCalls d.1).value.map BinaryScoreMove.erase) :=
    List.mem_map.mpr ⟨m, hv, rfl⟩
  rw [hmap] at hmem
  exact dnfBoostValidation_clears s r k γ sweepε δ cfg score g₀ d.1 m.erase he hcap hgc hgmag hmem

end LeanPapers.LowRankCuts
