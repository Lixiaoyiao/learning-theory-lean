import LeanPapers.LowRankCuts.DNFFactorBudget

/-! Exact grid extraction after truncating the exceptional factors of (23). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

private theorem readGrid_monomial {s ℓ m a : ℕ} (R : ℝ)
    (hm : m ≤ s) (ha : a ≤ m) :
    readGrid ℓ R (fun k : RootGridIndex s => rootGridNode s k.1^m * rootGridNode s k.2^a) =
      if m ≤ ℓ then (R:ℂ)^a else 0 := by
  let d : RootGridIndex s := (⟨m, Nat.lt_succ_of_le hm⟩, ⟨a, Nat.lt_succ_of_le (ha.trans hm)⟩)
  let u (e : RootGridIndex s) : ℂ := if e = d then 1 else 0
  have hu (z t : ℂ) : bivarEval u z t = z^m*t^a := by
    unfold bivarEval
    simp only [u, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  simp_rw [← hu]
  rw [readGrid_eq_truncatedCoefficients]
  have hd : d ∈ gridTruncDegrees s ℓ ↔ m ≤ ℓ := by
    simp [gridTruncDegrees, d, ha]
  simp only [u, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hd, d]

private theorem readGrid_mul_const {s ℓ : ℕ} (R : ℝ) (f : RootGridIndex s → ℂ) (z : ℂ) :
    readGrid ℓ R (fun k => f k*z) = readGrid ℓ R f * z := by
  simp only [readGrid, smul_eq_mul, Finset.sum_mul, mul_assoc]

private theorem readGrid_sum {s ℓ : ℕ} {K : Type*} [Fintype K] (R : ℝ) (f : K → RootGridIndex s → ℂ) :
    readGrid ℓ R (fun k => ∑ i, f i k) = ∑ i, readGrid ℓ R (f i) := by
  simp only [readGrid, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Evaluating the exceptional factor as a degree-`ℓ` polynomial gives
exactly the same extracted witness as using the full exceptional product.
The total grid degree dominates the sizes of both cluster families. -/
theorem readGrid_splitProduct_trimming {E J : Type*} [Fintype E] [Fintype J]
    {s : ℕ} (hs : Fintype.card E + Fintype.card J ≤ s) (ℓ : ℕ) (R : ℝ) (f : E → ℂ) (g : J → ℂ) :
    readGrid ℓ R (fun k : RootGridIndex s =>
      (∏ i, (1-rootGridNode s k.1*f i)) * (∏ j, (1-rootGridNode s k.1*rootGridNode s k.2*g j))) =
    readGrid ℓ R (fun k : RootGridIndex s =>
      degreeTruncatedProduct (fun i => -(rootGridNode s k.1*f i)) ℓ *
        (∏ j, (1-rootGridNode s k.1*rootGridNode s k.2*g j))) := by
  let m (U : Finset E) (V : Finset J) := U.card + V.card
  let c (U : Finset E) (V : Finset J) := (∏ i ∈ U, -f i)*(∏ j ∈ V, -g j)
  let P (U : Finset E) (V : Finset J) (k : RootGridIndex s) :=
    (rootGridNode s k.1 ^ (m U V) * rootGridNode s k.2 ^ V.card) * c U V
  have hfull (k : RootGridIndex s) : (∏ i, (1-rootGridNode s k.1*f i)) *
      (∏ j, (1-rootGridNode s k.1*rootGridNode s k.2*g j)) =
      ∑ U : Finset E, ∑ V : Finset J, P U V k := by
    simp only [sub_eq_add_neg, Finset.prod_one_add, Finset.powerset_univ]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro V _
    simp only [neg_mul_eq_mul_neg, Finset.prod_mul_distrib, Finset.prod_const, P, c, m, pow_add]
    ring
  have htrim (k : RootGridIndex s) : degreeTruncatedProduct (fun i => -(rootGridNode s k.1*f i)) ℓ *
      (∏ j, (1-rootGridNode s k.1*rootGridNode s k.2*g j)) =
      ∑ U : Finset E, ∑ V : Finset J, if U.card ≤ ℓ then P U V k else 0 := by
    unfold degreeTruncatedProduct
    simp only [sub_eq_add_neg, Finset.prod_one_add, Finset.powerset_univ, Finset.sum_filter]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U _
    by_cases hU : U.card ≤ ℓ
    · simp only [if_pos hU, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro V _
      simp only [neg_mul_eq_mul_neg, Finset.prod_mul_distrib, Finset.prod_const, P, c, m, pow_add]
      ring
    · simp [hU]
  simp_rw [hfull, htrim, readGrid_sum]
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro V _
  by_cases hU : U.card ≤ ℓ
  · simp only [if_pos hU]
  · have hM : m U V ≤ s := (Nat.add_le_add (Finset.card_le_univ U) (Finset.card_le_univ V)).trans hs
    have hMV : V.card ≤ m U V := Nat.le_add_left _ _
    have hℓ : ¬m U V ≤ ℓ := by unfold m; omega
    have hz : readGrid ℓ R (P U V) = 0 := by
      change readGrid ℓ R (fun k : RootGridIndex s =>
        (rootGridNode s k.1^m U V * rootGridNode s k.2^V.card)*c U V) = 0
      rw [readGrid_mul_const, readGrid_monomial R hM hMV, if_neg hℓ, zero_mul]
    simp only [if_neg hU]
    rw [show readGrid ℓ R (fun _ : RootGridIndex s => (0:ℂ)) = 0 by simp [readGrid]]
    exact hz

end
end LeanPapers.LowRankCuts
