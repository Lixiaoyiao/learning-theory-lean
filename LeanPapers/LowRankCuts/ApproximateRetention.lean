import LeanPapers.LowRankCuts.SpectralRetention

/-! Covariance retention from a certified approximate diagonalization. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] {H K : ℕ}

/-- Select any certified set of (K) columns with the greatest diagonal
entries in (Q^mathsf{T} A Q). Repeated diagonal entries may occur. -/
theorem approximateRetain_cut (φ : Fin H → X → ℝ) (hφ : UniformON φ)
    (g : X × Y → ℝ) (A Q : Matrix (Fin H) (Fin H) ℝ)
    (hQ : Qᵀ * Q = 1 ∧ Q * Qᵀ = 1) (sel : Fin K ↪ Fin H)
    (hclose : frobenius (A - covarianceMatrix g φ) ≤ 1 / (100 * (K : ℝ)))
    (hoff : let E := Qᵀ * A * Q
      frobenius (E - Matrix.diagonal (fun i => E i i)) ≤ 1 / (100 * (K : ℝ)))
    (htop : let E := Qᵀ * A * Q
      ∀ i ∉ Finset.univ.map sel, ∀ j ∈ Finset.univ.map sel, E i i ≤ E j j) :
    ∃ c : CovarianceCutCertificate g K, ∀ z,
      rowProjection φ g z - rowProjection (rotationFamily φ Q ∘ sel) g z =
        discardedComponent g c.basis c.retained z := by
  let ψ := rotationFamily φ Q
  let E := Qᵀ * A * Q
  have hψ := rotated_family_orthonormal φ hφ Q (orthogonal_columns Q hQ.1)
  have hc : frobenius (covarianceMatrix g ψ - E) ≤ 1 / (100 * (K : ℝ)) := by
    calc
      _ = frobenius (Qᵀ * (covarianceMatrix g φ - A) * Q) := by
        rw [covariance_rotatedFamily]
        simp only [E, Matrix.mul_sub, Matrix.sub_mul]
      _ = frobenius (covarianceMatrix g φ - A) := frobenius_orthogonal_conjugation _ _ hQ.2
      _ = frobenius (A - covarianceMatrix g φ) := by
        rw [← frobenius_neg (A - covarianceMatrix g φ), neg_sub]
      _ ≤ _ := hclose
  refine ⟨⟨H, ψ, hψ, Finset.univ.map sel, by simp, E, hc, hoff, htop⟩, ?_⟩
  intro z
  have hp : rowProjection ψ g z = rowProjection φ g z :=
    square_rotation_preserves_projection φ Q (orthogonal_rows Q hQ.2) g z.1 z.2
  change rowProjection φ g z - rowProjection (ψ ∘ sel) g z =
    discardedComponent g ψ (Finset.univ.map sel) z
  rw [← hp, projection_of_selected_basis]
  exact projection_diff_is_discarded ψ g _ z

end
end LeanPapers.LowRankCuts
