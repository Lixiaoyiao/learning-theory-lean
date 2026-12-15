import Juntas.CountBounds
import Juntas.Upper
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A sufficient threshold is log₂ n ≥ 128. The actual budgets here
are integers and work uniformly in r and the requested sample exponent. -/
noncomputable section
open Finset Real
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n L r a : ℕ}

omit [DecidableEq ι] in
theorem search_budget_bound {K : ℕ} (hl : 128 ≤ L) (hr : r ≤ L) (hk : K ≤ L)
    (hn : 1 ≤ Fintype.card ι) (hu : Fintype.card ι ≤ 2^(L+1)) :
    probeBudget r (probes ι K).card ≤ ((L+1)^5 : ℕ) := by
  have ht := logarithm_probe hl hn hu hk (probes_le ι K)
  have hh : (128:ℝ) ≤ L := by exact_mod_cast hl
  have h₁ : (r:ℝ) ≤ L := by exact_mod_cast hr
  unfold probeBudget
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 36*r)) ?_
  have he : (108:ℝ)*r ≤ ((L:ℝ)+1)^3 := by
    refine le_trans (b := ((L:ℝ)+1)^2) (by nlinarith) ?_
    gcongr <;> linarith
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ((L:ℝ)+1))]

def firstCount (L : ℕ) := (L+1)^5
def secondCount (L n a : ℕ) := (L+1)^5 * 2^(a-1) * n^(a-1)

/-- Theorem 10: with the supplied integer cutoff a, all the samples
fit within n^s, uniformly once 2^128 ≤ n. -/
theorem upper_ten {F : Family ι} (h : Valid F) (ho : F.card % 2 = 1)
    (hr : (positions F).card ≤ r) (hrL : r ≤ L)
    (ha : 1 ≤ a) (ha' : a*a ≤ r) {s : ℝ} (hs : (a:ℝ) ≤ s)
    (hl : 128 ≤ L) (hn : 2^L ≤ Fintype.card ι) (hu : Fintype.card ι ≤ 2^(L+1)) :
    ((firstCount L + secondCount L (Fintype.card ι) a : ℕ) : ℝ) ≤
      (Fintype.card ι:ℝ)^s ∧
    2/3 ≤ mass (fun z : (Fin (firstCount L) → Cube ι) ×
        (Fin (secondCount L (Fintype.card ι) a) → Cube ι) =>
      learnBlocks r a z.1 (threshold F ∘ z.1) z.2 (threshold F ∘ z.2) = F) := by
  have hp : 1 ≤ Fintype.card ι := le_trans (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) hn
  have hd : (a-1)*(a-1) ≤ L := by
    refine le_trans ?_ (ha'.trans hrL)
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h₁ : a-1 ≤ L := by nlinarith [Nat.sub_le a 1]
  constructor
  · have he := samples_slack hl hd hn
    rw [Nat.sub_add_cancel ha] at he
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hs)
    rw [Real.rpow_natCast]
    exact_mod_cast he
  apply blocks_exact h ho hr ha (by unfold firstCount; positivity)
  · exact search_budget_bound hl hrL ((Nat.div_le_self r a).trans hrL) hp hu
  · exact fit_budget_bound hl hrL h₁ hp

end Juntas
