import LeanPapers.LowRankCuts.RationalSampling
import LeanPapers.LowRankCuts.RationalTop
import LeanPapers.LowRankCuts.JacobiEvaluation

/-! Executable feature-chain extensions with a rational covariance cut. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def rationalExtensionIndex (d : ℕ) : Fin (2 * d) ≃ Fin d × Bool :=
  (finCongr (Nat.mul_comm 2 d)).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv))

def PrefixChain.basis {j d : ℕ} (p : PrefixChain j d) (i : Fin d) (x : Cube (Fin j)) :=
  (p.features x).get i

def rationalCandidate {j d : ℕ} (p : PrefixChain j d) (i : Fin (2 * d))
    (x : Cube (Fin (j + 1))) : ℚ :=
  let q := rationalExtensionIndex d i
  p.basis q.1 (fun k => x k.castSucc) * (if q.2 then rationalBit (x (Fin.last j)) else 1)

theorem rationalCandidate_cast {j d : ℕ} (p : PrefixChain j d) :
    (fun i => realCast (rationalCandidate p i)) =
      extendPrefixFamily (fun i => realCast (p.basis i)) ∘ rationalExtensionIndex d := by
  funext i x
  have hx₀ : (fun k : Fin j => x k.castSucc) = Fin.init x := rfl
  rcases he : rationalExtensionIndex d i with ⟨k, b⟩
  cases b <;> cases hx : x (Fin.last j) <;>
    simp [rationalCandidate, extendPrefixFamily, tensorFamily, snocCubeEquiv, Fin.snocEquiv,
      bitBasis, rationalBit, bitValue, he, hx₀, hx]

theorem rationalCandidate_ON {j d : ℕ} (p : PrefixChain j d)
    (h : UniformON (fun i => realCast (p.basis i))) :
    UniformON (fun i => realCast (rationalCandidate p i)) := by
  rw [rationalCandidate_cast]
  intro i k
  simpa using extendPrefixFamily_ON _ h (rationalExtensionIndex d i) (rationalExtensionIndex d k)

theorem projectAt_rationalCandidate {n j d : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (p : PrefixChain j d) :
    projectAt order hj g (fun i => realCast (rationalCandidate p i)) =
      projectAt order hj.le g (fun i => realCast (p.basis i)) := by
  rw [rationalCandidate_cast, ← projectAt_extend order hj]
  funext z
  exact rowProjection_reindex (rationalExtensionIndex d) _ _ _

def rationalRetainedColumns {H : ℕ} (A : Matrix (Fin H) (Fin H) ℚ) (K : ℕ) :
    Matrix (Fin H) (Fin (min H K)) ℚ :=
  if h : H ≤ K then fun i j => if i = finCongr (min_eq_left h) j then 1 else 0
  else
    let (B, U) := rationalDiagonalizeEager A (1 / (100 * (K : ℚ)))
    let sel := rationalTop (fun i => B i i) (show K ≤ H by omega)
    fun i j => U i (sel (finCongr (min_eq_right (show K ≤ H by omega)) j))

theorem rationalExtend_basis {j d k : ℕ} (p : PrefixChain j d)
    (U : Matrix (Fin (2 * d)) (Fin k) ℚ) (x : Cube (Fin (j + 1))) (a : Fin k) :
    (PrefixChain.extend p (fun z i => U ((rationalExtensionIndex d).symm z) i)).basis a x =
      ∑ i, rationalCandidate p i x * U i a := by
  rw [← (rationalExtensionIndex d).symm.sum_comp (fun i => rationalCandidate p i x * U i a)]
  have hv (f : Fin k → ℚ) : (Vector.ofFn f).get a = f a := Vector.getElem_ofFn a.isLt
  unfold PrefixChain.basis PrefixChain.features
  simp only [hv, Fintype.sum_prod_type, Fintype.sum_bool, rationalCandidate,
    Equiv.apply_symm_apply, Bool.false_eq_true, if_false, if_true, mul_one, PrefixChain.basis]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rationalExtend_basis_cast {j d k : ℕ} (p : PrefixChain j d)
    (U : Matrix (Fin (2 * d)) (Fin k) ℚ) :
    (fun a => realCast ((PrefixChain.extend p (fun z i => U ((rationalExtensionIndex d).symm z) i)).basis a)) =
      fun a x => ∑ i, realCast (rationalCandidate p i) x * (U i a : ℝ) := by
  funext a x
  simp only [realCast_apply, rationalExtend_basis, Rat.cast_sum, Rat.cast_mul]

def rationalRetainedBasis {j d : ℕ} (p : PrefixChain j d)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℚ) (K : ℕ) : PrefixChain (j + 1) (min (2 * d) K) :=
  let W := materializeMatrix (rationalRetainedColumns A K)
  .extend p (fun z i => W ((rationalExtensionIndex d).symm z) i)

theorem rationalRetainedBasis_small {j d K : ℕ} (p : PrefixChain j d)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℚ) (h : 2 * d ≤ K) :
    (fun i => realCast ((rationalRetainedBasis p A K).basis i)) =
      (fun i => realCast (rationalCandidate p i)) ∘ finCongr (min_eq_left h) := by
  unfold rationalRetainedBasis
  simp only [materializeMatrix_eq, rationalExtend_basis_cast]
  funext i x
  simp [rationalRetainedColumns, h, apply_ite (Rat.cast : ℚ → ℝ), mul_ite]

theorem rationalRetainedBasis_large {j d K : ℕ} (p : PrefixChain j d)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℚ) (h : ¬ 2 * d ≤ K) :
    let (B, U) := rationalDiagonalize A (1 / (100 * (K : ℚ)))
    let sel := rationalTop (fun i => B i i) (show K ≤ 2 * d by omega)
    (fun i => realCast ((rationalRetainedBasis p A K).basis i)) =
      rotationFamily (fun i => realCast (rationalCandidate p i)) (realMatrix U) ∘ sel ∘
        finCongr (min_eq_right (show K ≤ 2 * d by omega)) := by
  unfold rationalRetainedBasis
  simp only [materializeMatrix_eq, rationalExtend_basis_cast]
  funext i x
  unfold rationalRetainedColumns
  simp only [dif_neg h, rationalDiagonalizeEager_eq, rotationFamily, Matrix.map_apply,
    Function.comp_apply, realCast_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem rationalRetainedBasis_ON {j d : ℕ} (p : PrefixChain j d)
    (hφ : UniformON (fun i => realCast (p.basis i)))
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℚ) (K : ℕ) :
    UniformON (fun i => realCast ((rationalRetainedBasis p A K).basis i)) := by
  have hcan := rationalCandidate_ON p hφ
  by_cases h : 2 * d ≤ K
  · rw [rationalRetainedBasis_small p A h]
    intro i k
    simpa using hcan (finCongr (min_eq_left h) i) (finCongr (min_eq_left h) k)
  · rw [rationalRetainedBasis_large p A h]
    let τ := 1 / (100 * (K : ℚ))
    let U := (rationalDiagonalize A τ).2
    have hU : Uᵀ * U = 1 := (rationalJacobi_spec A τ _ _).1
    have hQ : (realMatrix U)ᵀ * realMatrix U = 1 := by
      simpa [Matrix.transpose_map] using congrArg realMatrix hU
    have hor := rotated_family_orthonormal _ hcan _ (orthogonal_columns _ hQ)
    intro i k
    let B := (rationalDiagonalize A τ).1
    let sel := rationalTop (fun i => B i i) (show K ≤ 2 * d by omega)
    let re := finCongr (min_eq_right (show K ≤ 2 * d by omega))
    change correlation (rotationFamily _ (realMatrix U) (sel (re i)))
      (rotationFamily _ (realMatrix U) (sel (re k))) = _
    simpa using hor (sel (re i)) (sel (re k))

theorem rationalRetainedBasis_projection {X : Type*} [Fintype X] {j d K : ℕ}
    (p : PrefixChain j d) (hφ : UniformON (fun i => realCast (p.basis i)))
    (g : Cube (Fin (j + 1)) × X → ℝ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℚ) (hK : 0 < K)
    (hA : Aᵀ = A) (hfull : rationalFullEnergy A ≤ 4)
    (hclose : frobenius (realMatrix A - covarianceMatrix g (fun i => realCast (rationalCandidate p i))) ≤
      1 / (100 * (K : ℝ))) :
    (∀ z, rowProjection (fun i => realCast (rationalCandidate p i)) g z =
      rowProjection (fun i => realCast ((rationalRetainedBasis p A K).basis i)) g z) ∨
    ∃ c : CovarianceCutCertificate g K, ∀ z,
      rowProjection (fun i => realCast (rationalCandidate p i)) g z -
        rowProjection (fun i => realCast ((rationalRetainedBasis p A K).basis i)) g z =
          discardedComponent g c.basis c.retained z := by
  by_cases h : 2 * d ≤ K
  · left
    rw [rationalRetainedBasis_small p A h]
    intro z
    exact (rowProjection_reindex (finCongr (min_eq_left h)) _ _ _).symm
  · right
    rw [rationalRetainedBasis_large p A h]
    have hk : K ≤ 2 * d := by omega
    obtain ⟨c, hc⟩ := rationalSortedRetain_cut _ (rationalCandidate_ON p hφ) g A hK hk hA hfull hclose
    refine ⟨c, fun z => ?_⟩
    rw [← Function.comp_assoc, rowProjection_reindex]
    exact hc z

end LeanPapers.LowRankCuts
