import LeanPapers.LowRankCuts.NativeMaskMoments

/-! Relating the unmasked native polynomial to the original conjunction union. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {A J N : Type*} [Fintype A] [Fintype J]

def nativeClusterScale (native : N → Conjunction (Fin n)) (terms : J → Finset N) : ℝ :=
  ∏ i, (1-average (clusterOr native (terms i)))

theorem nativeClusterScale_bounds (native : N → Conjunction (Fin n)) (terms : J → Finset N)
    (hp : ∀ i, average (clusterOr native (terms i)) ≤ 1/2) :
    0 ≤ nativeClusterScale native terms ∧ nativeClusterScale native terms ≤ 1 := by
  have hn (i : J) : 0 ≤ average (clusterOr native (terms i)) := by
    apply average_nonneg
    intro x
    unfold clusterOr indicator
    split <;> norm_num
  constructor
  · exact Finset.prod_nonneg (fun i _ => by linarith [hp i])
  · apply Finset.prod_le_one
    · intro i _
      linarith [hp i]
    · intro i _
      linarith [hn i]

private theorem nativeClusterScale_mul_full (native : N → Conjunction (Fin n)) (terms : J → Finset N)
    (hp : ∀ i, average (clusterOr native (terms i)) ≤ 1/2) (x : Cube (Fin n)) :
    nativeClusterScale native terms * (∏ i, (1-centeredCluster native (terms i) x)) =
      ∏ i, (1-clusterOr native (terms i) x) := by
  unfold nativeClusterScale
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold centeredCluster
  have hn : 1 - average (clusterOr native (terms i)) ≠ 0 := by linarith [hp i]
  field_simp
  ring

theorem clusterSlice_native_unmasked (native : N → Conjunction (Fin n)) (terms : J → Finset N)
    (ℓ : ℕ) (x : Cube (Fin n)) :
    clusterSlice (trimmedClusterSubsets J ℓ) (fun i => walshCoeff (centeredCluster native (terms i))) x =
      clusterTruncation (fun i => centeredCluster native (terms i) x) ℓ := by
  have h (i : J) : realWalshExpansion (walshCoeff (centeredCluster native (terms i))) x =
      centeredCluster native (terms i) x := (walsh_inversion _ _).symm
  simp only [clusterSlice, trimmedClusterSubsets, clusterTruncation, h]

private theorem l2Norm_le_of_fourthMoment (v : Cube (Fin n) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : average (fun x => v x ^ 4) ≤ δ ^ 4) : l2Norm v ≤ δ := by
  have hnorm : complexL4Norm (fun x => (v x : ℂ)) ≤ δ := by
    apply complexL4Norm_le_of_fourthMoment _ hδ
    have h₀ (x : Cube (Fin n)) : 0 ≤ v x ^ 4 := by positivity
    simpa only [Complex.norm_real, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (h₀ _)] using h
  have hp : complexL4Norm (fun _ : Cube (Fin n) => (1 : ℂ)) ≤ 1 :=
    complexL4Norm_le_of_fourthMoment _ zero_le_one (by simp [average_const])
  have hc := l2Norm_realPart_le (fun x => (v x : ℂ))
  have hm := (complexL2Norm_mul_le (fun x => (v x : ℂ)) (fun _ => 1)).trans
    (mul_le_mul hnorm hp (Real.sqrt_nonneg _) hδ)
  simp only [mul_one] at hm
  simpa only [Complex.ofReal_re] using hc.trans hm

/-- B.5 for the actual native unmasked polynomial and native normalizer.
The two fourth-moment assumptions are the short and long truncation
budgets already proved for read-bounded families. -/
theorem nativeUnmaskedApproximation_l2 {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (short : A → Conjunction (Fin n)) (native : N → Conjunction (Fin n)) (terms : J → Finset N)
    (hp : ∀ i, average (clusterOr native (terms i)) ≤ 1/2) (ℓ₀ ℓ : ℕ)
    (hshort : average (fun x => ((∏ i, (1-indicator (short i).holds x)) -
        shortConjunctionPolynomial short ℓ₀ x)^4) ≤ γ^20)
    (hlong : average (fun x => ((∏ i, (1-centeredCluster native (terms i) x)) -
        clusterTruncation (fun i => centeredCluster native (terms i) x) ℓ)^4) ≤ γ^20) :
    let target (x : Cube (Fin n)) :=
      1-2*((∏ i, (1-indicator (short i).holds x))*(∏ j, (1-clusterOr native (terms j) x)))
    let approx := fiberClusterApproximant ℓ (nativeClusterScale native terms)
      (shortConjunctionPolynomial short ℓ₀) (fun i => walshCoeff (centeredCluster native (terms i)))
    l2Norm (fun x => approx x - target x) ≤ 6*γ^5 := by
  let a₀ := nativeClusterScale native terms
  let U (x : Cube (Fin n)) := ∏ i, (1-indicator (short i).holds x)
  let P := shortConjunctionPolynomial short ℓ₀
  let L (x : Cube (Fin n)) := ∏ i, (1-clusterOr native (terms i) x)
  let T (x : Cube (Fin n)) := a₀ * clusterTruncation (fun i => centeredCluster native (terms i) x) ℓ
  have ha := nativeClusterScale_bounds native terms hp
  have hshort₁ : l2Norm (fun x => U x - P x) ≤ γ^5 := by
    apply l2Norm_le_of_fourthMoment _ (by positivity)
    simpa only [U, P, show (γ^5)^4 = γ^20 by ring] using hshort
  have hP : average (fun x => P x ^ 4) ≤ 16 := by
    have h₁ : γ^20 ≤ 1 := by simpa using pow_le_pow_left₀ hγ hγ₁ 20
    have h := shortConjunctionPolynomial_L4_le_two short ℓ₀ (hshort.trans h₁)
    have he : complexL4Norm (fun x => (P x : ℂ))^4 ≤ (2:ℝ)^4 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 4
    rw [complexL4Norm_fourth] at he
    have hp₀ (x : Cube (Fin n)) : 0 ≤ P x ^ 4 := by positivity
    simpa only [P, Complex.norm_real, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (hp₀ _), show (2:ℝ)^4 = 16 by norm_num] using he
  have hL (x : Cube (Fin n)) : |L x| ≤ 1 := by
    unfold L
    rw [Finset.abs_prod]
    apply Finset.prod_le_one
    · intro i _
      positivity
    · intro i _
      unfold clusterOr indicator
      split <;> norm_num
  have hT : average (fun x => (L x - T x)^4) ≤ γ^20 := by
    refine (average_mono ?_).trans hlong
    intro x
    rw [show L x = a₀ * (∏ i, (1-centeredCluster native (terms i) x)) from
      (nativeClusterScale_mul_full native terms hp x).symm]
    rw [show T x = a₀ * _ from rfl, ← mul_sub, mul_pow]
    have ha₄ : a₀^4 ≤ 1 := by simpa using pow_le_pow_left₀ ha.1 ha.2 4
    exact mul_le_of_le_one_left (by positivity) ha₄
  have hh := clusterTruncation_combined_l2 U P L T hγ hshort₁ hL hP hT
  dsimp only
  have he (x : Cube (Fin n)) : fiberClusterApproximant ℓ a₀ P
      (fun i => walshCoeff (centeredCluster native (terms i))) x - (1-2*(U x*L x)) =
        2 * (U x*L x - P x*T x) := by
    rw [fiberClusterApproximant, clusterSlice_native_unmasked]
    unfold T
    ring
  change l2Norm (fun x => fiberClusterApproximant ℓ a₀ P
      (fun i => walshCoeff (centeredCluster native (terms i))) x - (1-2*(U x*L x))) ≤ _
  simp_rw [he, real_l2Norm_scale 2 (by norm_num)]
  linarith

end
end LeanPapers.LowRankCuts
