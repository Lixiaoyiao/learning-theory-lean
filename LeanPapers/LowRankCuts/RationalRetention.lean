import LeanPapers.LowRankCuts.ApproximateRetention
import LeanPapers.LowRankCuts.JacobiConvergence

/-! Soundness of retaining columns from the rational Jacobi output. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

variable {H K : ℕ}

noncomputable abbrev realMatrix (A : Matrix (Fin H) (Fin H) ℚ) : Matrix (Fin H) (Fin H) ℝ :=
  A.map (Rat.castHom ℝ)

theorem frobenius_diagonal_sub_realMatrix (A : Matrix (Fin H) (Fin H) ℚ) :
    frobenius (realMatrix A - Matrix.diagonal (fun i => realMatrix A i i)) =
      Real.sqrt (rationalOffEnergy A : ℝ) := by
  unfold frobenius frobeniusSquared rationalOffEnergy
  congr 1
  simp only [Fintype.sum_prod_type, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Matrix.diagonal_apply_ne]

/-- The rational Jacobi map certifies a valid cut when the rational input is a
good covariance estimate and the retained columns are the largest diagonal entries. -/
theorem rationalRetain_cut {X Y : Type*} [Fintype X] [Fintype Y]
    (φ : Fin H → X → ℝ) (hφ : UniformON φ) (g : X × Y → ℝ)
    (A : Matrix (Fin H) (Fin H) ℚ) (hH : 0 < H) (hK : 0 < K)
    (hA : Aᵀ = A) (hfull : rationalFullEnergy A ≤ 4)
    (hclose : frobenius (realMatrix A - covarianceMatrix g φ) ≤ 1 / (100 * (K : ℝ)))
    (sel : Fin K ↪ Fin H)
    (htop : let B := (rationalDiagonalize A (1 / (100 * (K : ℚ)))).1
      ∀ i ∉ Finset.univ.map sel, ∀ j ∈ Finset.univ.map sel, B i i ≤ B j j) :
    let Q := realMatrix (rationalDiagonalize A (1 / (100 * (K : ℚ)))).2
    ∃ c : CovarianceCutCertificate g K, ∀ z,
      rowProjection φ g z - rowProjection (rotationFamily φ Q ∘ sel) g z =
        discardedComponent g c.basis c.retained z := by
  let τ := 1 / (100 * (K : ℚ))
  let B := (rationalDiagonalize A τ).1
  let U := (rationalDiagonalize A τ).2
  let Q := realMatrix U
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hs := rationalDiagonalize_spec hA hfull hH hτ
  change Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ B = Uᵀ * A * U ∧ rationalOffEnergy B ≤ τ ^ 2 at hs
  have hQ : Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
    constructor
    · simpa [Q, Matrix.transpose_map] using congrArg realMatrix hs.1
    · simpa [Q, Matrix.transpose_map] using congrArg realMatrix hs.2.1
  have hcastB : realMatrix B = Qᵀ * realMatrix A * Q := by
    rw [hs.2.2.1]
    change ((Uᵀ * A) * U).map (Rat.castHom ℝ) =
      (U.map (Rat.castHom ℝ))ᵀ * A.map (Rat.castHom ℝ) * U.map (Rat.castHom ℝ)
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  refine approximateRetain_cut φ hφ g (realMatrix A) Q hQ sel hclose ?_ ?_
  · dsimp only
    rw [← hcastB, frobenius_diagonal_sub_realMatrix]
    have hbound : (rationalOffEnergy B : ℝ) ≤ (τ : ℝ) ^ 2 := by exact_mod_cast hs.2.2.2
    have hτcast : (τ : ℝ) = 1 / (100 * (K : ℝ)) := by
      dsimp [τ]
      push_cast
      rfl
    rw [← hτcast]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hbound⟩
  · dsimp only at htop ⊢
    rw [← hcastB]
    intro i hi j hj
    change (B i i : ℝ) ≤ (B j j : ℝ)
    change ∀ i ∉ Finset.univ.map sel, ∀ j ∈ Finset.univ.map sel, B i i ≤ B j j at htop
    exact_mod_cast htop i hi j hj

end LeanPapers.LowRankCuts
