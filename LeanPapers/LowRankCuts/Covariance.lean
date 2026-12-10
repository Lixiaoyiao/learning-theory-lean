import LeanPapers.LowRankCuts.Basic

/-! Section 2.1: two independent prefixes at one shared suffix. -/

namespace LeanPapers.LowRankCuts

noncomputable section

open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

def projectedCoordinate (g : X × Y → ℝ) (φ : X → ℝ) (y : Y) : ℝ :=
  average (fun x => g (x, y) * φ x)

def covarianceEntry (g : X × Y → ℝ) (φ ψ : X → ℝ) : ℝ :=
  average (fun y => projectedCoordinate g φ y * projectedCoordinate g ψ y)

def sharedSuffixSample (g : X × Y → ℝ) (φ ψ : X → ℝ) (t : Y × (X × X)) : ℝ :=
  g (t.2.1, t.1) * g (t.2.2, t.1) * φ t.2.1 * ψ t.2.2

theorem average_sharedSuffixSample (g : X × Y → ℝ) (φ ψ : X → ℝ) :
    average (sharedSuffixSample g φ ψ) = covarianceEntry g φ ψ := by
  rw [average_prod]
  unfold covarianceEntry
  congr 1
  funext y
  have h : (fun p : X × X => sharedSuffixSample g φ ψ (y, p)) =
      (fun p : X × X => (g (p.1, y) * φ p.1) * (g (p.2, y) * ψ p.2)) := by
    funext p
    unfold sharedSuffixSample
    ring
  rw [h]
  exact average_prod_mul (fun x => g (x, y) * φ x) (fun x => g (x, y) * ψ x)

theorem unit_secondMoment_sharedSuffixSample [Nonempty Y] {g : X × Y → ℝ}
    (hg : IsBounded g) {φ ψ : X → ℝ} (hφ : l2Sq φ = 1) (hψ : l2Sq ψ = 1) :
    l2Sq (sharedSuffixSample g φ ψ) ≤ 1 := by
  unfold l2Sq
  rw [average_prod, ← average_const (Ω := Y) (1 : ℝ)]
  apply average_mono
  intro y
  calc
    _ ≤ average (fun p : X × X => φ p.1 ^ 2 * ψ p.2 ^ 2) := by
      apply average_mono
      intro p
      have hx : g (p.1, y) ^ 2 ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hg (p.1, y)) 2
        simpa [sq_abs] using h
      have hx' : g (p.2, y) ^ 2 ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hg (p.2, y)) 2
        simpa [sq_abs] using h
      calc
        _ = (g (p.1, y) ^ 2 * g (p.2, y) ^ 2) * (φ p.1 ^ 2 * ψ p.2 ^ 2) := by
          unfold sharedSuffixSample
          ring
        _ ≤ (1 * 1) * (φ p.1 ^ 2 * ψ p.2 ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx hx' (sq_nonneg _) zero_le_one)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
    _ = 1 := by
      rw [average_prod_mul (fun x => φ x ^ 2) (fun x => ψ x ^ 2)]
      change l2Sq φ * l2Sq ψ = _
      rw [hφ, hψ, one_mul]

theorem covariance_symmetric (g : X × Y → ℝ) (φ ψ : X → ℝ) :
    covarianceEntry g φ ψ = covarianceEntry g ψ φ := by
  unfold covarianceEntry
  simp only [mul_comm]

end

end LeanPapers.LowRankCuts
