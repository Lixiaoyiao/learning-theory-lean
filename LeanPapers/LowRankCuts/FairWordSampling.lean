import LeanPapers.LowRankCuts.BinarySpectralSize
import LeanPapers.LowRankCuts.WeakTrialValidation

/-! Uniform fixed-width words formed from independent fair bits. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

theorem binaryValue_injective (n : ℕ) : Function.Injective (binaryValue n) := by
  induction n with
  | zero =>
    intro a b _
    cases a
    cases b
    rfl
  | succ n ih =>
    intro a b hab
    rcases a with ⟨a, as⟩
    rcases b with ⟨b, bs⟩
    change binaryBit a + 2 * binaryValue n as = binaryBit b + 2 * binaryValue n bs at hab
    cases a <;> cases b <;> simp only [binaryBit] at hab
    · exact congrArg (Prod.mk false) (ih (by omega))
    · omega
    · omega
    · exact congrArg (Prod.mk true) (ih (by omega))

def binaryWordFinEquiv (n : ℕ) : BinaryWord n ≃ Fin (2 ^ n) where
  toFun x := ⟨binaryValue n x, binaryValue_lt n x⟩
  invFun x := binaryEncode n x
  left_inv x := binaryValue_injective n (binaryEncode_value n _ (binaryValue_lt n x))
  right_inv x := Fin.ext (binaryEncode_value n _ x.isLt)

noncomputable def fairWordLaw (n : ℕ) : Law (BinaryWord n) :=
  sampleLaw (trialUniformLaw Bool) n

theorem fairWordLaw_mass (n : ℕ) (x : BinaryWord n) :
    (fairWordLaw n).mass x = ((2 : ℝ) ^ n)⁻¹ := by
  classical
  induction n with
  | zero =>
    cases x
    simp [fairWordLaw, sampleLaw, Law.point]
  | succ n ih =>
    change (trialUniformLaw Bool).mass x.1 * (fairWordLaw n).mass x.2 = _
    rw [ih x.2, pow_succ, mul_inv, mul_comm]
    simp [trialUniformLaw]

theorem fairWordLaw_expect_lt (n c : ℕ) (hc : c ≤ 2 ^ n) :
    (fairWordLaw n).expect (indicator (fun x => binaryValue n x < c)) = (c : ℝ) / 2 ^ n := by
  classical
  have hpoint (x : BinaryWord n) :
      indicator (fun y => binaryValue n y < c) x = (if binaryValue n x < c then (1 : ℝ) else 0) := by
    by_cases h : binaryValue n x < c <;> simp [indicator, h]
  simp only [Law.expect, fairWordLaw_mass, ← Finset.mul_sum, hpoint]
  have hsum : (∑ x : BinaryWord n, if binaryValue n x < c then (1 : ℝ) else 0) =
      ∑ i : Fin (2 ^ n), if i.val < c then (1 : ℝ) else 0 :=
    (binaryWordFinEquiv n).sum_comp (fun i => if i.val < c then 1 else 0)
  rw [hsum]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < c then (1 : ℝ) else 0)]
  have hs : ((Finset.range (2 ^ n)).filter fun i => i < c) = Finset.range c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hs]
  simp [div_eq_mul_inv, mul_comm]

end LeanPapers.LowRankCuts



