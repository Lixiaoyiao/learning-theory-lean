import LeanPapers.LowRankCuts.FairBernoulliSampler

/-! The fixed entropy budget of the capped rational Bernoulli sampler. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law)

theorem fairBernoulliTape_card (w m : ℕ) :
    Fintype.card (Samples (BinaryWord w) m) = 2 ^ fairBernoulliInputBits w m := by
  induction m with
  | zero => simp [Samples, fairBernoulliInputBits]
  | succ m ih =>
    have h := Fintype.card_congr (binaryWordFinEquiv w)
    rw [Fintype.card_fin] at h
    change Fintype.card (BinaryWord w × Samples (BinaryWord w) m) = _
    rw [Fintype.card_prod, h, ih]
    simp only [fairBernoulliInputBits, Nat.succ_mul, pow_add, Nat.mul_comm]

theorem fairBernoulliTape_mass (w m : ℕ) (tape : Samples (BinaryWord w) m) :
    (fairBernoulliTapeLaw w m).mass tape = ((2 : ℝ) ^ fairBernoulliInputBits w m)⁻¹ := by
  classical
  induction m with
  | zero => cases tape; simp [fairBernoulliTapeLaw, fairBernoulliInputBits, sampleLaw, Law.point]
  | succ m ih =>
    change (fairWordLaw w).mass tape.1 * (fairBernoulliTapeLaw w m).mass tape.2 = _
    rw [fairWordLaw_mass, ih]
    unfold fairBernoulliInputBits
    rw [Nat.succ_mul, pow_add, mul_inv]
    ac_rfl

end LeanPapers.LowRankCuts

