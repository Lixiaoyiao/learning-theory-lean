import LeanPapers.LowRankCuts.FairBernoulliSampler
import LeanPapers.LowRankCuts.RationalWeak

/-! The learner's uniform covariance, terminal, and validation pools are
product laws of the fair coordinate bits already stored in each sample. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

theorem trialUniformLaw_prod (A B : Type*) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    trialUniformLaw (A × B) = (trialUniformLaw A).prod (trialUniformLaw B) := by
  apply Law.ext
  funext a
  simp [trialUniformLaw, Law.prod, Fintype.card_prod, mul_comm]

theorem trialUniformLaw_samples (A : Type*) [Fintype A] [Nonempty A] (m : ℕ) :
    trialUniformLaw (Samples A m) = sampleLaw (trialUniformLaw A) m := by
  induction m with
  | zero =>
    apply Law.ext
    funext a
    cases a
    simp [trialUniformLaw, sampleLaw, Law.point, Samples]
  | succ m ih =>
    change trialUniformLaw (A × Samples A m) = (trialUniformLaw A).prod (sampleLaw (trialUniformLaw A) m)
    rw [trialUniformLaw_prod, ih]

noncomputable def fairCubeLaw (n : ℕ) : Law (Cube (Fin n)) :=
  Law.pi (fun _ => trialUniformLaw Bool)

theorem fairCubeLaw_eq_uniform (n : ℕ) : fairCubeLaw n = trialUniformLaw (Cube (Fin n)) := by
  apply Law.ext
  funext x
  have h : Fintype.card (Cube (Fin n)) = 2 ^ n := by
    rw [Fintype.card_pi_const Bool, Fintype.card_bool]
  simp only [fairCubeLaw, Law.pi, trialUniformLaw, Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, h, Nat.cast_pow, inv_pow]

noncomputable def fairPooledCubeLaw (n m b : ℕ) : Law (Samples (Samples (Cube (Fin n)) m) b) :=
  sampleLaw (sampleLaw (fairCubeLaw n) m) b

theorem fairPooledCubeLaw_eq_uniform (n m b : ℕ) :
    fairPooledCubeLaw n m b = trialUniformLaw (Samples (Samples (Cube (Fin n)) m) b) := by
  rw [fairPooledCubeLaw, fairCubeLaw_eq_uniform, ← trialUniformLaw_samples, ← trialUniformLaw_samples]

noncomputable def fairCutPoolLaw (n j m b : ℕ) : Law (CutPool n j m b) :=
  sampleLaw (sampleLaw ((fairCubeLaw (n-j)).prod ((fairCubeLaw j).prod (fairCubeLaw j))) m) b

theorem fairCutPoolLaw_eq_uniform (n j m b : ℕ) :
    fairCutPoolLaw n j m b = trialUniformLaw (CutPool n j m b) := by
  simp only [fairCutPoolLaw, fairCubeLaw_eq_uniform, ← trialUniformLaw_prod, ← trialUniformLaw_samples]

noncomputable def fairPrefixPoolLaw (n m b : ℕ) : (j : ℕ) → Law (PrefixTape n m b j)
  | 0 => trialUniformLaw Unit
  | j+1 => (fairPrefixPoolLaw n m b j).prod (fairCutPoolLaw n (j+1) m b)

theorem fairPrefixPoolLaw_eq_uniform (n m b j : ℕ) :
    fairPrefixPoolLaw n m b j = trialUniformLaw (PrefixTape n m b j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (fairPrefixPoolLaw n m b j).prod (fairCutPoolLaw n (j+1) m b) =
      trialUniformLaw (PrefixTape n m b j × CutPool n (j+1) m b)
    rw [ih, fairCutPoolLaw_eq_uniform, trialUniformLaw_prod]

noncomputable def fairSpectralPoolLaw (n R : ℕ) (ε : ℚ) : Law (RationalSweepSeed n R ε) :=
  let K := rationalSweepWidth (n+1) R ε
  let d := rationalSweepTerminalDim n R ε
  (fairPrefixPoolLaw (n+1) (rationalBlockSamples (rationalCovTolerance K)) (realPrefixBlocks n K) n).prod
    (fairPooledCubeLaw (n+1) (rationalBlockSamples (rationalTerminalTolerance d ε)) (sweepConfidenceBlocks d))

theorem fairSpectralPoolLaw_eq_uniform (n R : ℕ) (ε : ℚ) :
    fairSpectralPoolLaw n R ε = trialUniformLaw (RationalSweepSeed n R ε) := by
  simp only [fairSpectralPoolLaw, fairPrefixPoolLaw_eq_uniform, fairPooledCubeLaw_eq_uniform,
    ← trialUniformLaw_prod]

end LeanPapers.LowRankCuts

