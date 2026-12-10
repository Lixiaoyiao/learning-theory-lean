import LeanPapers.LowRankCuts.RationalRetention

/-! The good covariance event implies the Jacobi input norm bound. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

theorem covariance_frobeniusSquared_le {X Y I : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype I]
    [DecidableEq I] (g : X × Y → ℝ) (φ : I → X → ℝ) (hφ : UniformON φ)
    (hg : IsBounded g) : frobeniusSquared (covarianceMatrix g φ) ≤ 1 := by
  let C := covarianceMatrix g φ
  have hdiag (i : I) : C i i = l2Sq (projectedCoordinate g (φ i)) := by
    simp only [C, covarianceMatrix, covarianceEntry, l2Sq, pow_two]
  have htr₀ : 0 ≤ ∑ i, C i i := Finset.sum_nonneg (fun i _ => hdiag i ▸ l2Sq_nonneg _)
  have htr₁ : ∑ i, C i i ≤ 1 := (covariance_trace_le g φ hφ).trans (by
    unfold l2Sq
    rw [← average_const (Ω := X × Y) (1 : ℝ)]
    apply average_mono
    intro x
    have h := pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
    simpa only [sq_abs, one_pow] using h)
  have hij (i j : I) : C i j ^ 2 ≤ C i i * C j j := by
    have h := abs_correlation_le (projectedCoordinate g (φ i)) (projectedCoordinate g (φ j))
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq] at hs
    rw [hdiag, hdiag]
    exact hs
  unfold frobeniusSquared
  calc
    _ ≤ ∑ p : I × I, C p.1 p.1 * C p.2 p.2 := Finset.sum_le_sum fun p _ => hij p.1 p.2
    _ = (∑ i, C i i) ^ 2 := by
      rw [pow_two, Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ ≤ 1 := by nlinarith

theorem rationalFullEnergy_cast {H : ℕ} (A : Matrix (Fin H) (Fin H) ℚ) :
    (rationalFullEnergy A : ℝ) = frobeniusSquared (realMatrix A) := by
  unfold rationalFullEnergy frobeniusSquared
  simp [Fintype.sum_prod_type]

theorem rational_covariance_full_bound {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {H K : ℕ}
    (hK : 0 < K) (g : X × Y → ℝ) (hg : IsBounded g)
    (φ : Fin H → X → ℝ) (hφ : UniformON φ) (A : Matrix (Fin H) (Fin H) ℚ)
    (hclose : frobenius (realMatrix A - covarianceMatrix g φ) ≤ 1 / (100 * (K : ℝ))) :
    rationalFullEnergy A ≤ 4 := by
  let B := realMatrix A
  let C := covarianceMatrix g φ
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hδ : frobenius (B - C) ≤ 1 / 100 := hclose.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have herr : frobeniusSquared (B - C) ≤ (1 / 100 : ℝ) ^ 2 :=
    (Real.sqrt_le_iff.mp hδ).2
  have hC := covariance_frobeniusSquared_le g φ hφ hg
  change frobeniusSquared C ≤ 1 at hC
  rw [← Rat.cast_le (K := ℝ), rationalFullEnergy_cast]
  change frobeniusSquared B ≤ (4 : ℝ)
  calc
    _ ≤ ∑ p : Fin H × Fin H, (2 * (B - C) p.1 p.2 ^ 2 + 2 * C p.1 p.2 ^ 2) := by
      unfold frobeniusSquared
      apply Finset.sum_le_sum
      intro p _
      rw [Matrix.sub_apply]
      nlinarith [sq_nonneg (B p.1 p.2 - 2 * C p.1 p.2)]
    _ = 2 * frobeniusSquared (B - C) + 2 * frobeniusSquared C := by
      simp [frobeniusSquared, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

end
end LeanPapers.LowRankCuts
