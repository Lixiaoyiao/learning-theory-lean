import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanPapers.LowRankCuts.CovarianceGeometry

/-!
The rank-sensitive pairing estimate in Lemma A.1. Orthonormalizing the column
space gives the same estimate as nuclear/operator norm duality.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]

private def scaledCoordinates (v : EuclideanSpace ℝ X) (x : X) : ℝ :=
  Real.sqrt (Fintype.card X : ℝ) * v x

private theorem correlation_scaledCoordinates (v w : EuclideanSpace ℝ X) :
    correlation (scaledCoordinates v) (scaledCoordinates w) = inner ℝ v w := by
  let c : ℝ := Fintype.card X
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos (α := X))
  have hsum :
      (∑ x, (Real.sqrt c * v x) * (Real.sqrt c * w x)) =
        c * ∑ x, v x * w x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    calc
      _ = Real.sqrt c ^ 2 * (v x * w x) := by ring
      _ = _ := by rw [Real.sq_sqrt hc.le]
  change c⁻¹ * (∑ x, (Real.sqrt c * v x) * (Real.sqrt c * w x)) = _
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change v i * w i = w i * v i
  exact mul_comm _ _

/-- Each column of a matrix expands in a common orthonormal family indexed
by the ordinary matrix rank. -/
theorem uniform_column_basis (A : Matrix X Y ℝ) :
    ∃ φ : Fin (cutRank A) → X → ℝ, UniformON φ ∧
      ∀ x y, A x y =
        ∑ i, projectedCoordinate (fun p : X × Y => A p.1 p.2) (φ i) y * φ i x := by
  classical
  let e : EuclideanSpace ℝ X ≃ₗ[ℝ] (X → ℝ) := WithLp.linearEquiv 2 ℝ _
  let S : Submodule ℝ (X → ℝ) := Submodule.span ℝ (Set.range A.col)
  let W : Submodule ℝ (EuclideanSpace ℝ X) := S.map e.symm.toLinearMap
  have hrank : Module.finrank ℝ W = cutRank A := by
    unfold W
    rw [LinearEquiv.finrank_map_eq]
    exact (Matrix.rank_eq_finrank_span_cols A).symm
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hrank)
  let φ (i : Fin (cutRank A)) : X → ℝ := scaledCoordinates (b i : EuclideanSpace ℝ X)
  refine ⟨φ, ?_, ?_⟩
  · intro i j
    unfold φ
    rw [correlation_scaledCoordinates, ← Submodule.coe_inner]
    exact b.inner_eq_ite i j
  · intro x y
    let s := Real.sqrt (Fintype.card X : ℝ)
    have hs : 0 < s := Real.sqrt_pos.mpr
      (show (0 : ℝ) < Fintype.card X by exact_mod_cast Fintype.card_pos)
    have hmem : e.symm (A.col y) ∈ W := by
      apply Submodule.mem_map_of_mem
      exact Submodule.subset_span ⟨y, rfl⟩
    let v : W := ⟨s⁻¹ • e.symm (A.col y), W.smul_mem _ hmem⟩
    have hv : scaledCoordinates (v : EuclideanSpace ℝ X) = A.col y := by
      funext z
      change s * (s⁻¹ * A z y) = A z y
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    have hcoord (i : Fin (cutRank A)) :
        projectedCoordinate (fun p : X × Y => A p.1 p.2) (φ i) y = inner ℝ (b i) v := by
      change correlation (A.col y) (φ i) = _
      rw [← hv]
      change correlation _ (scaledCoordinates (b i : EuclideanSpace ℝ X)) = _
      rw [correlation_scaledCoordinates, ← Submodule.coe_inner]
      exact real_inner_comm _ _
    let eval : W →ₗ[ℝ] ℝ := (LinearMap.proj x).comp (e.toLinearMap.comp W.subtype)
    have hrepr := congrArg eval (b.sum_repr' v)
    simp only [map_sum, map_smul, smul_eq_mul] at hrepr
    simp_rw [hcoord]
    have hvx := congrFun hv x
    change s * eval v = A x y at hvx
    rw [← hvx, ← hrepr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change s * (inner ℝ (b i) v * eval (b i)) = inner ℝ (b i) v * (s * eval (b i))
    ring

/-- Pairing against a rank-`r) cut costs at most `κ * √r` times the
approximant's normalized Hilbert–Schmidt norm. -/
theorem rank_pairing_le (d : X × Y → ℝ) (A : Matrix X Y ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hunit : ∀ f : X → ℝ, l2Sq f = 1 → l2Norm (projectedCoordinate d f) ≤ κ) :
    |correlation d (fun p : X × Y => A p.1 p.2)| ≤
      κ * Real.sqrt (cutRank A : ℝ) * cutL2 A := by
  obtain ⟨φ, hφ, hA⟩ := uniform_column_basis A
  let a (p : X × Y) := A p.1 p.2
  let b := projectedCoordinate a
  let m := projectedCoordinate d
  let e := fun i => l2Norm (b (φ i))
  have hsplit : correlation d a = ∑ i, correlation (b (φ i)) (m (φ i)) := by
    let swap : X × Y ≃ Y × X := Equiv.prodComm _ _
    calc
      _ = average (fun y => correlation (fun x => d (x, y)) (fun x => A x y)) := by
        unfold correlation
        rw [← average_equiv swap.symm (fun p : X × Y => d p * a p), average_prod]
        rfl
      _ = average (fun y => ∑ i, b (φ i) y * m (φ i) y) := by
        congr 1
        funext y
        have heq : (fun x => A x y) = fun x => ∑ i, b (φ i) y * φ i x := funext fun x => hA x y
        rw [heq]
        exact correlation_fintype_linear_right (fun x => d (x, y)) (fun i => b (φ i) y) φ
      _ = _ := average_fintype_sum _
  have hco (i : Fin (cutRank A)) : l2Sq (φ i) = 1 := by
    have h := hφ i i
    simpa only [if_pos rfl, correlation, l2Sq, pow_two] using h
  have htrace : ∑ i, l2Sq (b (φ i)) ≤ l2Sq a := by
    have h := covariance_trace_le a φ hφ
    simpa [covarianceMatrix, covarianceEntry, l2Sq, b, pow_two] using h
  have hsum : (∑ i, e i) ≤ Real.sqrt (cutRank A : ℝ) * cutL2 A := by
    have hnon : 0 ≤ ∑ i, e i := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hn : 0 ≤ Real.sqrt (cutRank A : ℝ) * cutL2 A :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ hnon hn).mp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (cutRank A) => (1 : ℝ)) e
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_fin,
      e, l2Norm_sq] at hcs
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    change (∑ i, e i) ^ 2 ≤ (cutRank A : ℝ) * l2Norm a ^ 2
    rw [l2Norm_sq]
    exact hcs.trans (mul_le_mul_of_nonneg_left htrace (Nat.cast_nonneg _))
  change |correlation d a| ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ i, |correlation (b (φ i)) (m (φ i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, κ * e i := by
      apply Finset.sum_le_sum
      intro i _
      exact (abs_correlation_le _ _).trans (by
        simpa only [mul_comm, e] using
          mul_le_mul_of_nonneg_left (hunit (φ i) (hco i)) (Real.sqrt_nonneg (l2Sq (b (φ i)))))
    _ = κ * (∑ i, e i) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hκ

end

end LeanPapers.LowRankCuts
