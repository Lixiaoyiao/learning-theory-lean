import LeanPapers.LowRankCuts.RankPairing

/-!
The one-cut loss in Appendix A.1, from the actual covariance of the residual
and an ordinary matrix-rank approximant.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

theorem orthonormal_expansion_sq (φ : I → X → ℝ) (hφ : UniformON φ) (a : I → ℝ) :
    l2Sq (fun x => ∑ i, a i * φ i x) = ∑ i, a i ^ 2 := by
  let p : X → ℝ := fun x => ∑ i, a i * φ i x
  have hlin (v : X → ℝ) : correlation v p = ∑ i, a i * correlation v (φ i) :=
    correlation_fintype_linear_right v a φ
  change l2Sq p = _
  have heq : l2Sq p = correlation p p := by simp only [l2Sq, correlation, pow_two]
  rw [heq, hlin]
  apply Finset.sum_congr rfl
  intro i _
  rw [correlation_comm p, hlin]
  unfold UniformON at hφ
  simp [hφ, mul_ite, pow_two]

def discardedComponent (g : X × Y → ℝ) (φ : I → X → ℝ) (retain : Finset I) :
    X × Y → ℝ := fun p => ∑ i,
  (if i ∈ retain then 0 else projectedCoordinate g (φ i) p.2) * φ i p.1

theorem discarded_sq_le (g : X × Y → ℝ) (φ : I → X → ℝ) (hφ : UniformON φ)
    (retain : Finset I) : l2Sq (discardedComponent g φ retain) ≤ l2Sq g := by
  unfold l2Sq
  let swap : X × Y ≃ Y × X := Equiv.prodComm _ _
  rw [← average_equiv swap.symm (fun p : X × Y => discardedComponent g φ retain p ^ 2),
    average_prod, ← average_equiv swap.symm (fun p : X × Y => g p ^ 2), average_prod]
  apply average_mono
  intro y
  change l2Sq (fun x => ∑ i,
    (if i ∈ retain then 0 else projectedCoordinate g (φ i) y) * φ i x) ≤
    l2Sq (fun x => g (x, y))
  rw [orthonormal_expansion_sq φ hφ]
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (uniform_bessel (fun x => g (x, y)) φ hφ)
  change (if i ∈ retain then 0 else projectedCoordinate g (φ i) y) ^ 2 ≤
    projectedCoordinate g (φ i) y ^ 2
  by_cases h : i ∈ retain
  · simpa [h] using sq_nonneg (projectedCoordinate g (φ i) y)
  · simp [h]

theorem discarded_action_le (g : X × Y → ℝ) (φ : I → X → ℝ) (hφ : UniformON φ)
    (retain : Finset I) {L : ℝ} (hL : 0 ≤ L)
    (hunit : ∀ v : I → ℝ, (∑ i, v i ^ 2) = 1 →
      (∀ i ∈ retain, v i = 0) → euclideanQuadratic (covarianceMatrix g φ) v ≤ L)
    (f : X → ℝ) (hf : l2Sq f = 1) :
    l2Norm (projectedCoordinate (discardedComponent g φ retain) f) ≤ Real.sqrt L := by
  let w (i : I) := if i ∈ retain then 0 else correlation f (φ i)
  have hkill : ∀ i ∈ retain, w i = 0 := fun _ hi => if_pos hi
  have hsum : ∑ i, w i ^ 2 ≤ 1 := by
    rw [← hf]
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans (uniform_bessel f φ hφ)
    by_cases hi : i ∈ retain
    · simpa [w, hi] using sq_nonneg (correlation f (φ i))
    · simp [w, hi]
  have heq (y : Y) :
      projectedCoordinate (discardedComponent g φ retain) f y =
        ∑ i, w i * projectedCoordinate g (φ i) y := by
    change correlation (fun x => ∑ i,
      (if i ∈ retain then 0 else projectedCoordinate g (φ i) y) * φ i x) f = _
    rw [correlation_comm, correlation_fintype_linear_right]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ retain <;> simp [w, hi, mul_comm]
  have hquad := quadratic_le_of_unit_bound (covarianceMatrix g φ) retain hunit w hkill
  rw [covariance_quadratic] at hquad
  unfold l2Norm
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt hL]
  unfold l2Sq
  simp_rw [heq]
  exact hquad.trans (by simpa using mul_le_mul_of_nonneg_left hsum hL)

/-- The loss incurred at this cut, with the Frobenius estimation and
diagonalization tolerances kept explicit. -/
theorem one_cut_loss [Nonempty X] [Nonempty Y]
    (g v : X × Y → ℝ) (hg : IsBounded g) (A : Matrix X Y ℝ)
    (φ : I → X → ℝ) (hφ : UniformON φ) (retain : Finset I) (Ĉ : Matrix I I ℝ)
    {e η ζ : ℝ}
    (hclose : frobenius (covarianceMatrix g φ - Ĉ) ≤ e)
    (hoff : frobenius (Ĉ - Matrix.diagonal (fun i => Ĉ i i)) ≤ η)
    (htop : ∀ i ∉ retain, ∀ j ∈ retain, Ĉ i i ≤ Ĉ j j)
    (happrox : l2Norm (fun p => v p - A p.1 p.2) ≤ ζ) :
    |correlation (discardedComponent g φ retain) v| ≤
      Real.sqrt (1 / ((retain.card : ℝ) + 1) + 2 * e + η) *
        Real.sqrt (cutRank A : ℝ) * cutL2 A + ζ := by
  let C := covarianceMatrix g φ
  let L := 1 / ((retain.card : ℝ) + 1) + 2 * e + η
  have he : 0 ≤ e := (Real.sqrt_nonneg _).trans hclose
  have hη : 0 ≤ η := (Real.sqrt_nonneg _).trans hoff
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC (i : I) : 0 ≤ C i i := average_nonneg (fun _ => mul_self_nonneg _)
  have hbounded : l2Sq g ≤ 1 := by
    unfold l2Sq
    rw [← average_const (Ω := X × Y) (1 : ℝ)]
    apply average_mono
    intro z
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
  have htrace : ∑ i, C i i ≤ 1 := (covariance_trace_le g φ hφ).trans hbounded
  have hunit : ∀ u : I → ℝ, (∑ i, u i ^ 2) = 1 → (∀ i ∈ retain, u i = 0) →
      euclideanQuadratic C u ≤ L :=
    fun u hu hkill =>
      discarded_covariance_quadratic_le C Ĉ retain u hC htrace hclose hoff htop hu hkill
  have hcontract : l2Norm (discardedComponent g φ retain) ≤ 1 := by
    unfold l2Norm
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simpa only [one_pow] using (discarded_sq_le g φ hφ retain).trans hbounded⟩
  have hpair := rank_pairing_le (discardedComponent g φ retain) A (Real.sqrt_nonneg L)
    (discarded_action_le g φ hφ retain hL hunit)
  exact cut_pairing_budget hpair hcontract happrox

end

end LeanPapers.LowRankCuts
