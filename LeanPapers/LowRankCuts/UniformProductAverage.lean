import LeanPapers.LowRankCuts.Basic

/-! Uniform averages of independent finite coordinates. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

theorem average_uniform_pi_prod {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (v : (i : I) → X i → ℝ) :
    average (fun x : ∀ i : I, X i => ∏ i, v i (x i)) = ∏ i, average (v i) := by
  simp only [average,Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib,
    ← Fintype.prod_sum,Finset.prod_mul_distrib]

end LeanPapers.LowRankCuts
