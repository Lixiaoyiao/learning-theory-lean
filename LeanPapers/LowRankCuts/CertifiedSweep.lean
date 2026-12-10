import LeanPapers.LowRankCuts.SweepBudget

/-!
Successful-run version of Lemma A.1, from the computed covariance and final
coefficient certificates. The hypotheses concern the basis extensions and
numerical events along a realized run.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

theorem correlation_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f g : Y → ℝ) : correlation (f ∘ e) (g ∘ e) = correlation f g :=
  average_equiv e (fun z => f z * g z)

theorem l2Norm_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) : l2Norm (f ∘ e) = l2Norm f :=
  congrArg Real.sqrt (average_equiv e (fun z => f z ^ 2))

structure CovarianceCutCertificate {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X × Y → ℝ) (K : ℕ) where
  dimension : ℕ
  basis : Fin dimension → X → ℝ
  orthonormal : UniformON basis
  retained : Finset (Fin dimension)
  size : retained.card = K
  estimate : Matrix (Fin dimension) (Fin dimension) ℝ
  close : frobenius (covarianceMatrix g basis - estimate) ≤ 1 / (100 * (K : ℝ))
  offDiagonal : frobenius (estimate - Matrix.diagonal (fun i => estimate i i)) ≤ 1 / (100 * (K : ℝ))
  top : ∀ i ∉ retained, ∀ j ∈ retained, estimate i i ≤ estimate j j

def sweepPrefixEquiv {n : ℕ} (order : Equiv.Perm (Fin n)) (j : ℕ) (hj : j < n - 1) :
    Cube (Fin (j + 1)) × Cube (Fin (n - (j + 1))) ≃ Cube (Fin n) :=
  joinCubeEquiv (prefixLayout (by omega) order)

theorem weak_prediction_of_covariance_run {n R K d : ℕ} (hn : 0 < n) (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (g v : Cube (Fin n) → ℝ) (hg : IsBounded g)
    {B γ : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hv : l2Norm v ≤ B) (hedge : γ ≤ correlation g v)
    (hsize : 256 * (n : ℝ) ^ 2 * (R : ℝ) * (B + 1) ^ 2 ≤ (K : ℝ) * γ ^ 2)
    (hvrank : HasLowRankCuts order v R (γ / (16 * (n : ℝ))))
    (p : ℕ → Cube (Fin n) → ℝ) (hstart : p 0 = g)
    (hcuts : ∀ j (hj : j < n - 1),
      let e := sweepPrefixEquiv order j hj
      p j = p (j + 1) ∨
      ∃ c : CovarianceCutCertificate (g ∘ e) K, ∀ u,
        p j (e u) - p (j + 1) (e u) =
          discardedComponent (g ∘ e) c.basis c.retained u)
    (φ : Fin d → Cube (Fin n) → ℝ) (hφ : UniformON φ)
    (hfinal : p (n - 1) = orthogonalExpansion g φ)
    (coeff : Fin d → ℝ)
    (hcoeff : (∑ i, (correlation g (φ i) - coeff i) ^ 2) ≤ (γ ^ 2 / (64 * B ^ 2)) ^ 2) :
    let h : Cube (Fin n) → ℝ := fun x => clip ((∑ i, coeff i * φ i x) / 2)
    IsBounded h ∧ γ ^ 2 / (64 * B ^ 2) ≤ correlation g h := by
  let loss : ℝ := γ / (4 * (n : ℝ))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hloss : 0 ≤ loss := by positivity
  have hζ : γ / (16 * (n : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hcut (j : ℕ) (hj : j < n - 1) :
      correlation (p j) v - correlation (p (j + 1)) v ≤ loss := by
    let e := sweepPrefixEquiv order j hj
    rcases hcuts j hj with h | ⟨c, hd⟩
    · rw [h, sub_self]
      exact hloss
    · obtain ⟨A, hA, happrox⟩ := hvrank (j + 1) (by omega) (by omega)
      have hk : 0 < c.retained.card := c.size.symm ▸ hK
      have hp : l2Norm (v ∘ e) + γ / (16 * (n : ℝ)) ≤ B + 1 := by
        rw [l2Norm_equiv]
        exact add_le_add hv hζ
      have hclose : frobenius (covarianceMatrix (g ∘ e) c.basis - c.estimate) ≤
          1 / (100 * (c.retained.card : ℝ)) := by simpa [c.size] using c.close
      have hoff : frobenius (c.estimate - Matrix.diagonal (fun i => c.estimate i i)) ≤
          1 / (100 * (c.retained.card : ℝ)) := by simpa [c.size] using c.offDiagonal
      have hsize' :
          256 * (n : ℝ) ^ 2 * (R : ℝ) * (B + 1) ^ 2 ≤ (c.retained.card : ℝ) * γ ^ 2 := by
        simpa [c.size] using hsize
      have hs := one_cut_quantitative (g ∘ e) (v ∘ e) (fun u => hg (e u))
        A c.basis c.orthonormal c.retained c.estimate hn hk hγ hsize' hA hp
        hclose hoff c.top happrox
      calc
        _ = correlation (fun x => p j x - p (j + 1) x) v := by
          rw [correlation_comm (fun x => p j x - p (j + 1) x) v, correlation_sub_right,
            correlation_comm v (p j), correlation_comm v (p (j + 1))]
        _ = correlation ((fun x => p j x - p (j + 1) x) ∘ e) (v ∘ e) :=
          (correlation_equiv e _ _).symm
        _ = correlation (discardedComponent (g ∘ e) c.basis c.retained) (v ∘ e) := by
          congr 1
          exact funext hd
        _ ≤ |correlation (discardedComponent (g ∘ e) c.basis c.retained) (v ∘ e)| := le_abs_self _
        _ ≤ loss := hs
  have hbudget : ((n - 1 : ℕ) : ℝ) * loss ≤ γ / 2 := by
    have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    calc
      _ ≤ (n : ℝ) * loss := mul_le_mul_of_nonneg_right hle hloss
      _ = γ / 4 := by dsimp [loss]; field_simp
      _ ≤ _ := by linarith
  have hP : correlation g (p (n - 1)) = l2Sq (p (n - 1)) := by
    rw [hfinal]
    unfold orthogonalExpansion
    rw [correlation_fintype_linear_right, orthonormal_expansion_sq φ hφ]
    simp only [pow_two]
  let uHat (x : Cube (Fin n)) := ∑ i, coeff i * φ i x
  have hestimate : l2Norm (fun x => p (n - 1) x - uHat x) ≤ γ ^ 2 / (64 * B ^ 2) := by
    have hf : (fun x => p (n - 1) x - uHat x) =
        fun x => ∑ i, (correlation g (φ i) - coeff i) * φ i x := by
      funext x
      rw [hfinal]
      simp only [orthogonalExpansion, uHat, sub_mul, Finset.sum_sub_distrib]
    rw [hf]
    unfold l2Norm
    rw [orthonormal_expansion_sq φ hφ]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hcoeff⟩
  exact weak_prediction_of_certified_sweep p (n - 1) loss hB hγ hg hv hedge
    hstart hbudget hcut hP hestimate

end

end LeanPapers.LowRankCuts
