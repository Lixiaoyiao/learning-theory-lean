import LeanPapers.LowRankCuts.RationalDNFTrials
import LeanPapers.LowRankCuts.BinarySpectralBoostBounds

/-! Score selection preserves the denominator of one spectral proposal. -/

namespace LeanPapers.LowRankCuts

private theorem sampleValues_mem_image {X Y : Type*} (f : X → Y) {a : ℕ}
    (tape : Samples X a) {y : Y} (hy : y ∈ sampleValues f a tape) : ∃ x, f x = y := by
  induction a with
  | zero => simp [sampleValues] at hy
  | succ a ih =>
    change y ∈ f tape.1 :: sampleValues f a tape.2 at hy
    rcases List.mem_cons.mp hy with h | h
    · exact ⟨tape.1, h.symm⟩
    · exact ih tape.2 h

theorem rationalValidatedTrials_common_den {Ω Seed : Type*} (weak : Seed → Ω → ℚ) (g : Ω → ℚ)
    (γ : ℚ) (a m b : ℕ) (trials : Samples Seed a) (pool : Samples (Samples Ω m) b)
    {e W : ℤ} (hW : 0 < W)
    (hweak : ∀ seed, ∃ d : ℤ, 0 < d ∧ d ≤ W ∧ ∀ x, ClearsDenominator (e * d) (weak seed x)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ W ∧
      ∀ x, ClearsDenominator (e * d) (rationalValidatedTrials weak g γ a m b trials pool x) := by
  cases hc : rationalTrialChoice weak g γ a m b trials pool with
  | none =>
    refine ⟨1, by decide, by omega, fun x => ?_⟩
    simp only [rationalValidatedTrials, hc, Option.getD_none]
    exact ClearsDenominator.zero _
  | some h =>
    have hmem : h ∈ sampleValues weak a trials := List.mem_of_find?_eq_some hc
    obtain ⟨seed, hrfl⟩ := sampleValues_mem_image weak trials hmem
    subst h
    simpa only [rationalValidatedTrials, hc, Option.getD_some] using hweak seed

theorem rationalDNFWeakFromBags_relative_den {n rank a m b : ℕ} (sweepε validationEdge : ℚ)
    (g : Cube (Fin (n + 1)) → ℚ) (bag : Fin (n + 1) → Finset (Fin (n + 1)))
    (tape : Samples ((Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n + 1))) m) b)
    (e : ℤ) (hg : ∀ x, ClearsDenominator (e * 2) (g x)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ rationalWeakDenFactorBound n rank sweepε ∧
      ∀ x, ClearsDenominator (e * d) (rationalDNFWeakFromBags sweepε validationEdge g bag tape pool x) := by
  unfold rationalDNFWeakFromBags
  exact rationalValidatedTrials_common_den _ _ _ _ _ _ _ _
    (rationalWeakDenFactorBound_pos n rank sweepε) (fun seed =>
      rationalSpectralWeak_relative_den n rank sweepε _ e g hg seed.2)

theorem rationalCommonDNFWeakScore_relative_den (n s r k : ℕ) (γ : ℚ)
    (g : Cube (Fin (n + 1)) → ℚ) (bag : Fin (n + 1) → Finset (Fin (n + 1)))
    (tape : CommonDNFTrialTape n s r k γ) (pool : CommonDNFValidationTape n s r k γ)
    (e : ℤ) (hg : ∀ x, ClearsDenominator (e * 2) (g x)) :
    let rank := commonDNFRank (n + 1) s r k γ
    let sweepε := 8 * (commonDNFHit k γ / commonDNFNorm s r k γ)
    ∃ d : ℤ, 0 < d ∧ d ≤ rationalWeakDenFactorBound n rank sweepε ∧
      ∀ x, ClearsDenominator (e * d) (commonDNFWeakScore n s r k γ g bag tape pool x) :=
  rationalDNFWeakFromBags_relative_den _ _ g bag tape pool e hg

theorem rationalDNFScoreFromTapes_relative_den {n rank a m b graphSamples : ℕ} (s r k : ℕ)
    (γ sweepε validationEdge : ℚ) (g : Cube (Fin (n + 1)) → ℚ)
    (z : EnergyTape (Fin (n + 1)) graphSamples × EnergyTape (Fin (n + 1)) graphSamples)
    (tape : Samples ((Fin (n + 1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n + 1))) m) b)
    (e : ℤ) (hg : ∀ x, ClearsDenominator (e * 2) (g x)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ rationalWeakDenFactorBound n rank sweepε ∧
      ∀ x, ClearsDenominator (e * d) (rationalDNFScoreFromTapes s r k γ sweepε validationEdge g z tape pool x) :=
  rationalDNFWeakFromBags_relative_den _ _ g _ tape pool e hg

theorem rationalDNFScore_relative_den (n s r k : ℕ) (γ : ℚ)
    (g : Cube (Fin (n + 1)) → ℚ) (z : RationalCommonDNFGraphTape (n + 1) s r k γ)
    (tape : RationalDNFTrialTape n s r k γ) (pool : RationalDNFValidationTape n s r k γ)
    (e : ℤ) (hg : ∀ x, ClearsDenominator (e * 2) (g x)) :
    let rank := rationalCommonDNFRank (n + 1) s r k γ
    let sweepε := 8 * (commonDNFHit k γ / rationalCommonDNFNorm s r k γ)
    ∃ d : ℤ, 0 < d ∧ d ≤ rationalWeakDenFactorBound n rank sweepε ∧
      ∀ x, ClearsDenominator (e * d) (rationalDNFScore n s r k γ g z tape pool x) :=
  rationalDNFScoreFromTapes_relative_den s r k γ _ _ g z tape pool e hg

end LeanPapers.LowRankCuts
