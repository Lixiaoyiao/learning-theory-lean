import LeanPapers.LowRankCuts.DNFBlockerPolynomial
import LeanPapers.LowRankCuts.WidthCutRank
import LeanPapers.LowRankCuts.SweepBudget

/-! An ℓ1 Walsh bound gives simultaneous low-rank approximations at all cuts. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def walshPartialSum (U : Finset (Cube I)) (f : Cube I → ℝ) (x : Cube I) : ℝ :=
  ∑ s ∈ U, walshCoeff f s * walsh s x

private theorem walshCoeff_partialSum (U : Finset (Cube I)) (f : Cube I → ℝ) (s : Cube I) :
    walshCoeff (walshPartialSum U f) s = if s ∈ U then walshCoeff f s else 0 := by
  have h (t : Cube I) : average (fun x => walshCoeff f t * walsh t x * walsh s x) =
      walshCoeff f t * (if t = s then 1 else 0) := by
    have he : (fun x => walshCoeff f t * walsh t x * walsh s x) =
        fun x => walshCoeff f t * (walsh t x * walsh s x) := by funext x; ring
    rw [he,average_const_mul,← correlation,walsh_orthonormal]
  calc
    _ = ∑ t ∈ U, average (fun x => walshCoeff f t * walsh t x * walsh s x) := by
      change average (fun x => walshPartialSum U f x * walsh s x) = _
      simp only [walshPartialSum,average,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [h,mul_ite,mul_one,mul_zero]; simp [Finset.sum_ite_eq']

theorem walsh_threshold_approximates (f : Cube I → ℝ) {t B : ℝ} {R : ℕ}
    (ht : 0 < t) (hB : walshL1 f ≤ B) (hR : B ≤ t*R) :
    let U := Finset.univ.filter (fun s : Cube I => t ≤ |walshCoeff f s|)
    U.card ≤ R ∧ l2Sq (fun x => f x - walshPartialSum U f x) ≤ t*B := by
  let U := Finset.univ.filter (fun s : Cube I => t ≤ |walshCoeff f s|)
  have hLeaves : t*(U.card:ℝ) ≤ walshL1 f := by
    calc
      _ = ∑ _s ∈ U, t := by simp [mul_comm]
      _ ≤ ∑ s ∈ U, |walshCoeff f s| := Finset.sum_le_sum (fun s hs => (Finset.mem_filter.mp hs).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _ => abs_nonneg _)
  refine ⟨by exact_mod_cast (mul_le_mul_iff_right₀ ht).mp (hLeaves.trans (hB.trans hR)),?_⟩
  rw [← walsh_parseval]
  have hTail (s : Cube I) : walshCoeff (fun x => f x-walshPartialSum U f x) s =
      walshCoeff f s - (if s ∈ U then walshCoeff f s else 0) := by
    unfold walshCoeff correlation
    simp_rw [sub_mul,average_sub]
    exact congrArg (fun b => walshCoeff f s-b) (walshCoeff_partialSum U f s)
  change (∑ s : Cube I, walshCoeff (fun x => f x-walshPartialSum U f x) s ^ 2) ≤ t*B
  simp_rw [hTail]
  calc
    _ ≤ ∑ s : Cube I, t*|walshCoeff f s| := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s ∈ U
      · rw [if_pos hs,sub_self,zero_pow (by decide)]
        positivity
      · have hLt : |walshCoeff f s| < t := lt_of_not_ge (fun h =>
          hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        rw [if_neg hs,sub_zero,← sq_abs,pow_two]
        exact mul_le_mul_of_nonneg_right hLt.le (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hB ht.le

private theorem walsh_splits {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ⊕ B ≃ I) (s : Cube I) (x : Cube A) (y : Cube B) :
    walsh s (joinCube e x y) = (walsh (fun a => s (e (.inl a))) x) * (walsh (fun b => s (e (.inr b))) y) := by
  unfold walsh
  rw [← e.prod_comp (fun i => walshBit (s i) (joinCube e x y i)),Fintype.prod_sum_type]
  simp [joinCube]

theorem walshPartialSum_cutRank {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ⊕ B ≃ I) (U : Finset (Cube I)) (f : Cube I → ℝ) :
    cutRank (unfoldCut e (walshPartialSum U f)) ≤ U.card := by
  let L (s : U) (x : Cube A) := walshCoeff f s.val * walsh (fun a => s.val (e (.inl a))) x
  let H (s : U) (y : Cube B) := walsh (fun b => s.val (e (.inr b))) y
  have h := rank_le_index (unfoldCut e (walshPartialSum U f)) L H (fun x y => by
    unfold unfoldCut walshPartialSum
    rw [← Finset.sum_attach U]
    apply Finset.sum_congr rfl
    intro s _
    simp only [L,H,walsh_splits]
    ring)
  simpa only [cutRank,Fintype.card_coe] using h

/-- Low Walsh ℓ1 of an L² approximation suffices for the serial spectral
learner's premise, uniformly in the supplied variable order. -/
theorem lowRankCuts_of_walshL1_approx {n R : ℕ} (order : Equiv.Perm (Fin n))
    (c f : Cube (Fin n) → ℝ) {t B ζ τ : ℝ} (ht : 0 < t)
    (hB : walshL1 f ≤ B) (hR : B ≤ t*R)
    (hT : t*B ≤ τ^2) (hτ : 0 ≤ τ) (hError : l2Norm (fun x => c x-f x) ≤ ζ) :
    HasLowRankCuts order c R (ζ+τ) := by
  let U := Finset.univ.filter (fun s : Cube (Fin n) => t ≤ |walshCoeff f s|)
  obtain ⟨hCard,hSq⟩ := walsh_threshold_approximates f ht hB hR
  have hTail : l2Norm (fun x => f x-walshPartialSum U f x) ≤ τ := by
    unfold l2Norm
    exact (Real.sqrt_le_iff.mpr ⟨hτ,hSq.trans hT⟩)
  intro j _ hj
  let e := prefixLayout hj.le order
  refine ⟨unfoldCut e (walshPartialSum U f),(walshPartialSum_cutRank e U f).trans hCard,?_⟩
  have hl : l2Norm (fun z => c z-walshPartialSum U f z) ≤ ζ+τ := by
    have he : (fun z => c z-walshPartialSum U f z) =
        fun z => (c z-f z)+(f z-walshPartialSum U f z) := by funext z; ring
    rw [he]
    exact (l2Norm_add_le _ _).trans (add_le_add hError hTail)
  unfold cutL2 l2Norm l2Sq at hl ⊢
  rw [show (fun p : Cube (Fin j) × Cube (Fin (n-j)) =>
      ((unfoldCut e c - unfoldCut e (walshPartialSum U f)) p.1 p.2)^2) =
        (fun p => (c (joinCubeEquiv e p)-walshPartialSum U f (joinCubeEquiv e p))^2) from rfl,
      average_equiv (joinCubeEquiv e) (fun z => (c z-walshPartialSum U f z)^2)]
  exact hl

def walshApproxRank (B τ : ℝ) : ℕ := ⌈(B+1)^2/τ^2⌉₊

theorem lowRankCuts_of_l2Sq_walshL1 {n : ℕ} (order : Equiv.Perm (Fin n))
    (c f : Cube (Fin n) → ℝ) {B τ : ℝ} (hB₀ : 0 ≤ B) (hτ : 0 < τ)
    (hB : walshL1 f ≤ B) (hSq : l2Sq (fun x => c x-f x) ≤ τ^2) :
    HasLowRankCuts order c (walshApproxRank B τ) (τ+τ) := by
  let t := τ^2/(B+1)
  have hPos : 0 < B+1 := by linarith
  have hT : 0 < t := div_pos (by positivity) hPos
  have hEq : t*((B+1)^2/τ^2) = B+1 := by dsimp [t]; field_simp
  have hR : B ≤ t*walshApproxRank B τ := by
    calc
      _ ≤ B+1 := by linarith
      _ = t*((B+1)^2/τ^2) := hEq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hT.le
  have hTail : t*B ≤ τ^2 := by
    calc
      _ ≤ t*(B+1) := mul_le_mul_of_nonneg_left (by linarith) hT.le
      _ = τ^2 := div_mul_cancel₀ _ hPos.ne'
  exact lowRankCuts_of_walshL1_approx order c f hT hB hR hTail hτ.le
    (Real.sqrt_le_iff.mpr ⟨hτ.le,hSq⟩)

end

end LeanPapers.LowRankCuts
