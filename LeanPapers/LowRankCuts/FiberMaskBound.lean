import LeanPapers.LowRankCuts.DNFMaskingCorrelation

/-! Averaging the independent and dependent parts of the DNF masking loss. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I H J : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J]

def trimmedClusterSubsets (J : Type*) [Fintype J] (ℓ : ℕ) : Finset (Finset J) :=
  Finset.univ.powerset.filter (fun U => U.card ≤ ℓ)

def independentClusterSubsets (S : J → Finset I) (ℓ : ℕ) : Finset (Finset J) :=
  (trimmedClusterSubsets J ℓ).filter (independentClusters S)

def dependentClusterSubsets (S : J → Finset I) (ℓ : ℕ) : Finset (Finset J) :=
  (trimmedClusterSubsets J ℓ).filter (fun U => ¬independentClusters S U)

def clusterSlice (F : Finset (Finset J)) (a : J → Cube I → ℝ) (x : Cube I) : ℝ :=
  ∑ U ∈ F, ∏ i ∈ U, -realWalshExpansion (a i) x

def fiberClusterApproximant (ℓ : ℕ) (a₀ : ℝ) (P : Cube I → ℝ)
    (a : J → Cube I → ℝ) (x : Cube I) : ℝ :=
  1-2*a₀*(P x * clusterSlice (trimmedClusterSubsets J ℓ) a x)

omit [DecidableEq J] in
theorem clusterSlice_split (S : J → Finset I) (ℓ : ℕ) (a : J → Cube I → ℝ) (x : Cube I) :
    clusterSlice (trimmedClusterSubsets J ℓ) a x =
      clusterSlice (independentClusterSubsets S ℓ) a x + clusterSlice (dependentClusterSubsets S ℓ) a x := by
  unfold clusterSlice independentClusterSubsets dependentClusterSubsets
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

omit [DecidableEq J] in
theorem independentCliqueLoss_eq_sub (S : J → Finset I) (ℓ : ℕ) (P : Cube I → ℝ)
    (a : J → Cube I → ℝ) (regular : J → Prop) (adj : I → I → Prop) (x : Cube I) :
    independentCliqueLoss S ℓ P a regular adj x =
      P x * (clusterSlice (independentClusterSubsets S ℓ) a x -
        clusterSlice (independentClusterSubsets S ℓ) (fun i => retainedRealModes (clusterCliqueKeep regular adj i) (a i)) x) := by
  simp only [independentCliqueLoss, clusterSlice, independentClusterSubsets, trimmedClusterSubsets,
    Finset.filter_filter, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

private theorem walshCoeff_scale (a : ℝ) (v : Cube I → ℝ) (s : Cube I) :
    walshCoeff (fun x => a * v x) s = a * walshCoeff v s := by
  simp only [walshCoeff, correlation, mul_assoc, average_const_mul]

private theorem correlation_scale_right (f v : Cube I → ℝ) (a : ℝ) :
    correlation f (fun x => a * v x) = a * correlation f v := by
  unfold correlation
  rw [← average_const_mul]
  congr 1
  funext x
  ring

private theorem correlation_add_right (f u v : Cube I → ℝ) :
    correlation f (fun x => u x + v x) = correlation f u + correlation f v := by
  simp only [correlation, mul_add, average_add]

private theorem l2Norm_bounded (f : Cube I → ℝ) (hf : IsBounded f) : l2Norm f ≤ 1 := by
  unfold l2Norm l2Sq
  rw [← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ((average_mono ?_).trans_eq (average_const (Ω := Cube I) 1))
  intro x
  simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (f x)) zero_le_one).mpr (hf x)


/-- The masking step uses one averaged missed-energy term. Dependent
summands in each of the two expansions are paid for using separate L²
budgets; the same fiber normalization is used in both polynomials. -/
theorem average_fiberClusterApproximant_masked_ge {Clusters : Cube H → Type*}
    [∀ h, Fintype (Clusters h)] (f : Cube (H ⊕ I) → ℝ) (hf : IsBounded f)
    (ℓ : ℕ) (a₀ : Cube H → ℝ) (ha₀ : ∀ h, 0 ≤ a₀ h ∧ a₀ h ≤ 1)
    (P : Cube H → Cube I → ℝ) (a : ∀ h, Clusters h → Cube I → ℝ)
    (S : ∀ h, Clusters h → Finset I) (regular : ∀ h, Clusters h → Prop) (adj : I → I → Prop)
    (missed : Finset (I × I)) (D : ℕ)
    {B d₁ d₂ : ℝ} (hB : 0 ≤ B) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hsupport : ∀ h u, ¬(walshDegree u + Fintype.card H ≤ D ∧ hasMissedPair missed u) →
      walshCoeff (independentCliqueLoss (S h) ℓ (P h) (a h) (regular h) adj) u = 0)
    (hind : ∀ h, l2Norm (independentCliqueLoss (S h) ℓ (P h) (a h) (regular h) adj) ≤ B)
    (hdep₁ : ∀ h, l2Norm (fun x => P h x * clusterSlice (dependentClusterSubsets (S h) ℓ) (a h) x) ≤ d₁)
    (hdep₂ : ∀ h, l2Norm (fun x => P h x * clusterSlice (dependentClusterSubsets (S h) ℓ)
      (fun i => retainedRealModes (clusterCliqueKeep (regular h) adj i) (a h i)) x) ≤ d₂) :
    let masked := fun h i => retainedRealModes (clusterCliqueKeep (regular h) adj i) (a h i)
    average (fun h => correlation (fun x => f (sumCube h x)) (fiberClusterApproximant ℓ (a₀ h) (P h) (masked h))) ≥
      average (fun h => correlation (fun x => f (sumCube h x)) (fiberClusterApproximant ℓ (a₀ h) (P h) (a h))) -
        2 * (B * Real.sqrt (average (fiberMissedEnergy f missed D)) + d₁ + d₂) := by
  let masked := fun h i => retainedRealModes (clusterCliqueKeep (regular h) adj i) (a h i)
  let F (h : Cube H) (x : Cube I) := f (sumCube h x)
  let E (h : Cube H) (x : Cube I) := a₀ h * independentCliqueLoss (S h) ℓ (P h) (a h) (regular h) adj x
  let dep₁ (h : Cube H) (x : Cube I) := a₀ h * (P h x * clusterSlice (dependentClusterSubsets (S h) ℓ) (a h) x)
  let dep₂ (h : Cube H) (x : Cube I) := a₀ h * (P h x * clusterSlice (dependentClusterSubsets (S h) ℓ) (masked h) x)
  have he (h : Cube H) (x : Cube I) :
      fiberClusterApproximant ℓ (a₀ h) (P h) (masked h) x =
        fiberClusterApproximant ℓ (a₀ h) (P h) (a h) x + 2*(E h x+dep₁ h x-dep₂ h x) := by
    have hindiff := independentCliqueLoss_eq_sub (S h) ℓ (P h) (a h) (regular h) adj x
    change independentCliqueLoss (S h) ℓ (P h) (a h) (regular h) adj x =
      P h x * (clusterSlice (independentClusterSubsets (S h) ℓ) (a h) x -
        clusterSlice (independentClusterSubsets (S h) ℓ) (masked h) x) at hindiff
    simp only [fiberClusterApproximant, E, dep₁, dep₂, hindiff]
    rw [clusterSlice_split (S h) ℓ (masked h), clusterSlice_split (S h) ℓ (a h)]
    ring
  have hbound (h : Cube H) (v : Cube I → ℝ) {b : ℝ} (hb : 0 ≤ b) (hv : l2Norm v ≤ b) :
      l2Norm (fun x => a₀ h * v x) ≤ b := by
    rw [real_l2Norm_scale _ (ha₀ h).1]
    exact (mul_le_mul_of_nonneg_left hv (ha₀ h).1).trans (mul_le_of_le_one_left hb (ha₀ h).2)
  have hE := average_cliqueMask_loss_le f E missed D hB
      (fun h s hs => by
        change walshCoeff (fun x => a₀ h * independentCliqueLoss (S h) ℓ (P h) (a h) (regular h) adj x) s = 0
        rw [walshCoeff_scale, hsupport h s hs, mul_zero])
      (fun h => hbound h _ hB (hind h))
  have hb (h : Cube H) (v : Cube I → ℝ) {b : ℝ} (hb : 0 ≤ b) (hv : l2Norm v ≤ b) :
      |correlation (F h) v| ≤ b :=
    (abs_correlation_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul (l2Norm_bounded _ (fun x => hf (sumCube h x))) hv
        (Real.sqrt_nonneg _) zero_le_one)
  have h₁ (h : Cube H) : -d₁ ≤ correlation (F h) (dep₁ h) :=
    (abs_le.mp (hb h _ hd₁ (hbound h _ hd₁ (hdep₁ h)))).1
  have h₂ (h : Cube H) : correlation (F h) (dep₂ h) ≤ d₂ :=
    (abs_le.mp (hb h _ hd₂ (hbound h _ hd₂ (hdep₂ h)))).2
  let base (h : Cube H) := correlation (F h) (fiberClusterApproximant ℓ (a₀ h) (P h) (a h))
  have hpoint (h : Cube H) :
      base h + 2*(correlation (F h) (E h)-d₁-d₂) ≤
        correlation (F h) (fiberClusterApproximant ℓ (a₀ h) (P h) (masked h)) := by
    rw [funext (he h),
      correlation_add_right (F h) (fiberClusterApproximant ℓ (a₀ h) (P h) (a h))
        (fun x => 2*(E h x+dep₁ h x-dep₂ h x)),
      correlation_scale_right (F h) (fun x => E h x+dep₁ h x-dep₂ h x) 2,
      correlation_sub_right (F h) (fun x => E h x+dep₁ h x) (dep₂ h),
      correlation_add_right (F h) (E h) (dep₁ h)]
    have := h₁ h
    have := h₂ h
    dsimp only [base]
    linarith
  have hm := average_mono hpoint
  rw [average_add, average_const_mul, average_sub, average_sub, average_const, average_const] at hm
  exact le_trans (by linarith [(abs_le.mp hE).1]) hm

end
end LeanPapers.LowRankCuts
