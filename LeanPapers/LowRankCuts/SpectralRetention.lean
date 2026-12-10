import LeanPapers.LowRankCuts.ExactSpectral
import LeanPapers.LowRankCuts.CertifiedSweep

/-! A measured covariance produces retained bases and cut certificates. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] {H K : ℕ}

def eigenIndex (H : ℕ) : Fin (Fintype.card (Fin H)) ≃ Fin H :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

def keepEigen (h : K ≤ H) : Fin K ↪ Fin H :=
  (Fin.castLEEmb (show K ≤ Fintype.card (Fin H) by simpa using h)).trans
    (eigenIndex H).toEmbedding

theorem keepEigen_top {A : Matrix (Fin H) (Fin H) ℝ} (hA : A.IsHermitian)
    (h : K ≤ H) (i j : Fin H)
    (hi : i ∉ Finset.univ.map (keepEigen h)) (hj : j ∈ Finset.univ.map (keepEigen h)) :
    hA.eigenvalues i ≤ hA.eigenvalues j := by
  obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj
  have hj' : (eigenIndex H).symm j = Fin.castLE (by simpa using h) k := by
    rw [← hk]
    simp [keepEigen]
  have hi' : K ≤ ((eigenIndex H).symm i).val := by
    by_contra! hi'
    let u : Fin K := ⟨((eigenIndex H).symm i).val, hi'⟩
    have hu : keepEigen h u = i := by
      change (eigenIndex H) (Fin.castLE (show K ≤ Fintype.card (Fin H) by simpa using h) u) = i
      have hh : Fin.castLE (show K ≤ Fintype.card (Fin H) by simpa using h) u =
          (eigenIndex H).symm i := Fin.ext rfl
      rw [hh, Equiv.apply_symm_apply]
    exact hi (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, hu⟩)
  unfold Matrix.IsHermitian.eigenvalues
  change hA.eigenvalues₀ ((eigenIndex H).symm i) ≤ hA.eigenvalues₀ ((eigenIndex H).symm j)
  apply hA.eigenvalues₀_antitone
  rw [hj']
  exact show k.val ≤ ((eigenIndex H).symm i).val by omega

/-- Each retained family is represented by exactly `min H K` coordinates. -/
def spectralRetain (φ : Fin H → X → ℝ)
    {A : Matrix (Fin H) (Fin H) ℝ} (hA : A.IsHermitian) :
    Fin (min H K) → X → ℝ :=
  if h : H ≤ K then φ ∘ finCongr (min_eq_left h)
  else rotationFamily φ (symmetricRotation hA) ∘ keepEigen (by omega : K ≤ H) ∘
    finCongr (min_eq_right (by omega : K ≤ H))

theorem spectralRetain_ON (φ : Fin H → X → ℝ) (hφ : UniformON φ)
    {A : Matrix (Fin H) (Fin H) ℝ} (hA : A.IsHermitian) :
    UniformON (spectralRetain (K := K) φ hA) := by
  unfold spectralRetain
  split_ifs with h
  · intro i j
    rw [Function.comp_apply, Function.comp_apply, hφ]
    simp
  · have hQ := (symmetricRotation_orthogonal hA).1
    have hon := rotated_family_orthonormal φ hφ (symmetricRotation hA) (orthogonal_columns _ hQ)
    intro i j
    simp only [Function.comp_apply]
    rw [hon]
    simp

omit [Fintype Y] in
theorem rowProjection_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (φ : J → X → ℝ) (g : X × Y → ℝ) (z : X × Y) :
    rowProjection (φ ∘ e) g z = rowProjection φ g z :=
  e.sum_comp (fun i => projectedCoordinate g (φ i) z.2 * φ i z.1)

omit [Fintype Y] in
theorem projection_of_selected_basis {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (sel : I ↪ J) (φ : J → X → ℝ) (g : X × Y → ℝ) (z : X × Y) :
    rowProjection (φ ∘ sel) g z = retainedProjection φ g (Finset.univ.map sel) z := by
  classical
  let keep := Finset.univ.map sel
  let f (i : J) := projectedCoordinate g (φ i) z.2 * φ i z.1
  calc
    _ = ∑ i ∈ keep, f i := (Finset.sum_map _ _ _).symm
    _ = ∑ i, if i ∈ keep then f i else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      unfold retainedProjection
      simp [f, keep, ite_mul]

theorem spectralRetain_cut (φ : Fin H → X → ℝ) (hφ : UniformON φ)
    {A : Matrix (Fin H) (Fin H) ℝ} (hA : A.IsHermitian) (g : X × Y → ℝ) (K : ℕ)
    (hclose : frobenius (A - covarianceMatrix g φ) ≤ 1 / (100 * (K : ℝ))) :
    (∀ z, rowProjection φ g z = rowProjection (spectralRetain (K := K) φ hA) g z) ∨
    ∃ c : CovarianceCutCertificate g K, ∀ z,
      rowProjection φ g z - rowProjection (spectralRetain (K := K) φ hA) g z =
        discardedComponent g c.basis c.retained z := by
  by_cases h : H ≤ K
  · left
    intro z
    simpa [spectralRetain, h] using (rowProjection_reindex (finCongr (min_eq_left h)) φ g z).symm
  · right
    let Q := symmetricRotation hA
    let ψ := rotationFamily φ Q
    let sel := keepEigen (show K ≤ H by omega)
    let keep := Finset.univ.map sel
    have hQ := symmetricRotation_orthogonal hA
    have hψ := rotated_family_orthonormal φ hφ Q (orthogonal_columns Q hQ.1)
    let E := Matrix.diagonal hA.eigenvalues
    have hE : Qᵀ * A * Q = E := symmetricRotation_conjugation hA
    have hc : frobenius (covarianceMatrix g ψ - E) ≤ 1 / (100 * (K : ℝ)) := by
      calc
        _ = frobenius (Qᵀ * (covarianceMatrix g φ - A) * Q) := by
          rw [covariance_rotatedFamily, ← hE, Matrix.mul_sub, Matrix.sub_mul]
        _ = frobenius (covarianceMatrix g φ - A) := frobenius_orthogonal_conjugation _ _ hQ.2
        _ = frobenius (A - covarianceMatrix g φ) := by rw [← frobenius_neg (A - covarianceMatrix g φ), neg_sub]
        _ ≤ _ := hclose
    have hdiag : frobenius (E - Matrix.diagonal fun i => E i i) = 0 := by
      simp [E, frobenius, frobeniusSquared]
    refine ⟨{
      dimension := H
      basis := ψ
      orthonormal := hψ
      retained := keep
      size := by simp [keep]
      estimate := E
      close := hc
      offDiagonal := by rw [hdiag]; positivity
      top := fun i hi j hj => by
        simpa [E] using keepEigen_top hA (show K ≤ H by omega) i j hi hj }, ?_⟩
    intro z
    have hψproj : rowProjection ψ g z = rowProjection φ g z :=
      square_rotation_preserves_projection φ Q (orthogonal_rows Q hQ.2) g z.1 z.2
    have hsel : rowProjection (spectralRetain (K := K) φ hA) g z = retainedProjection ψ g keep z := by
      rw [spectralRetain, dif_neg h]
      exact (rowProjection_reindex (finCongr (min_eq_right (show K ≤ H by omega)))
        (ψ ∘ sel) g z).trans (projection_of_selected_basis sel ψ g z)
    rw [← hψproj, hsel]
    exact projection_diff_is_discarded ψ g keep z

end

end LeanPapers.LowRankCuts
