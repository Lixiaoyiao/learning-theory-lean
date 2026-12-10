import LeanPapers.LowRankCuts.FairDNFSerialCodec

/-! The complete fair DNF source is uniform in its serialized bit coordinates. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

private theorem trialUniformLaw_rows (A : Type*) [Fintype A] [Nonempty A] (n : ℕ) :
    trialUniformLaw (Fin n → A) = Law.pi (fun _ : Fin n => trialUniformLaw A) := by
  apply Law.ext
  funext x
  simp only [trialUniformLaw, Law.pi, Fintype.card_pi_const, Nat.cast_pow, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow]

private theorem fairBernoulliTapeLaw_eq_uniform (w cap : ℕ) :
    fairBernoulliTapeLaw w cap = trialUniformLaw (Samples (BinaryWord w) cap) := by
  apply Law.ext
  funext x
  simp only [fairBernoulliTape_mass, trialUniformLaw, fairBernoulliTape_card, Nat.cast_pow, Nat.cast_ofNat]

theorem fairCenterTapeLaw_eq_uniform (n : ℕ) (q : ℚ) (cap : ℕ) :
    fairCenterTapeLaw (I := Fin n) q cap = trialUniformLaw (FairCenterTape (Fin n) q cap) := by
  simp only [fairCenterTapeLaw, fairBernoulliTapeLaw_eq_uniform, ← trialUniformLaw_rows]

theorem fairNoiseCubeTapeLaw_eq_uniform (n : ℕ) (α : ℚ) (cap : ℕ) :
    fairNoiseCubeTapeLaw (I := Fin n) α cap = trialUniformLaw (FairNoiseCubeTape (Fin n) α cap) := by
  simp only [fairNoiseCubeTapeLaw, fairBernoulliTapeLaw_eq_uniform,
    ← trialUniformLaw_prod, ← trialUniformLaw_rows]

theorem fairRationalGraphTapeLaw_eq_uniform (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :
    fairRationalGraphTapeLaw n s r k γ cap = trialUniformLaw (FairRationalGraphTape n s r k γ cap) := by
  simp only [fairRationalGraphTapeLaw, fairNoiseCubeTapeLaw_eq_uniform,
    ← trialUniformLaw_samples, ← trialUniformLaw_prod]

theorem dnfFairTrialLaw_eq_uniform (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :
    dnfFairTrialLaw n s r k γ cap = trialUniformLaw (DNFFairTrialTape n s r k γ cap) := by
  simp only [dnfFairTrialLaw, dnfFairSpectralLaw, fairSpectralPoolLaw_eq_uniform,
    fairCenterTapeLaw_eq_uniform, ← trialUniformLaw_prod, ← trialUniformLaw_samples]

theorem dnfFairWeakLaw_eq_uniform (n s r k : ℕ) (γ : ℚ) (cap : ℕ) :
    dnfFairWeakLaw n s r k γ cap = trialUniformLaw (DNFFairWeakTape n s r k γ cap) := by
  simp only [dnfFairWeakLaw, fairRationalGraphTapeLaw_eq_uniform, dnfFairTrialLaw_eq_uniform,
    fairPooledCubeLaw_eq_uniform, ← trialUniformLaw_prod]

theorem dnfFairRoundLaw_eq_uniform (n s r k : ℕ) (γ : ℚ) (cap : ℕ) (cfg : RationalBoostParameters) :
    dnfFairRoundLaw n s r k γ cap cfg = trialUniformLaw (DNFFairRoundTape n s r k γ cap cfg) := by
  simp only [dnfFairRoundLaw, dnfFairWeakLaw_eq_uniform, fairPooledCubeLaw_eq_uniform,
    ← trialUniformLaw_samples, ← trialUniformLaw_prod]

theorem dnfFairTrainingLaw_eq_uniform (n s r k : ℕ) (ε : ℚ) (cap : ℕ) :
    dnfFairTrainingLaw n s r k ε cap = trialUniformLaw (DNFFairTrainingTape n s r k ε cap) := by
  simp only [dnfFairTrainingLaw, dnfFairRoundLaw_eq_uniform, ← trialUniformLaw_samples]

theorem dnfFairTraining_exp_on_serial_bits (n s r k : ℕ) (ε : ℚ) (cap : ℕ) {B : ℕ}
    (e : DNFFairTrainingTape n s r k ε cap ≃ Cube (Fin B))
    (f : DNFFairTrainingTape n s r k ε cap → ℝ) :
    average (fun bits => f (e.symm bits)) = (dnfFairTrainingLaw n s r k ε cap).expect f := by
  rw [dnfFairTrainingLaw_eq_uniform]
  exact (average_equiv e.symm f).trans (by simp only [trialUniformLaw, Law.expect, average, Finset.mul_sum])

end LeanPapers.LowRankCuts

