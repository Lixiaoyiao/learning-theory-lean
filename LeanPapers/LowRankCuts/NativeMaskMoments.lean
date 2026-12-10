import LeanPapers.LowRankCuts.NativeFiberCorrelation

/-! The fourth-moment inputs in the native masking-correlation estimate. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {J N : Type*} [Fintype J] [DecidableEq N]

/-- Actual directed dependency edges of the surviving long-cluster supports.
The orientation chosen by width makes the narrower cluster the root. -/
def nativeDependencyEdges {n : ℕ} (S : J → Finset (Fin n)) (w : J → ℝ) : Finset (J × J) :=
  Finset.univ.filter (fun e => e.1 ≠ e.2 ∧ ¬Disjoint (S e.1) (S e.2) ∧ w e.1 ≤ w e.2)

theorem dependentClusterSubsets_has_edge {n : ℕ} (S : J → Finset (Fin n)) (w : J → ℝ) (ℓ : ℕ)
    (U : Finset J) (hU : U ∈ dependentClusterSubsets S ℓ) :
    ∃ e ∈ nativeDependencyEdges S w, e.1 ∈ U ∧ e.2 ∈ U := by
  have h := (Finset.mem_filter.mp hU).2
  unfold independentClusters at h
  push Not at h
  obtain ⟨i,hi,j,hj,hne,hdis⟩ := h
  by_cases hw : w i ≤ w j
  · exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hdis, hw⟩, hi,hj⟩
  · exact ⟨(j,i), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hne.symm, fun h => hdis h.symm, le_of_not_ge hw⟩, hj,hi⟩

/-- Uniform and dependent fourth-moment bounds for the two actual polynomials
used in B.10. The geometric input is the union-width gain for adjacent
clusters, and the numerical inputs compare the explicit bounds to B and δ. -/
theorem nativeCliqueSlice_moment_budgets {n r : ℕ} (hr : 0 < r)
    (native : N → Conjunction (Fin n)) (terms : J → Finset N)
    (hdisj : ∀ i j, i ≠ j → Disjoint (terms i) (terms j))
    (hread : ∀ v, ((Finset.univ.biUnion terms).filter (fun i => v ∈ (native i).support)).card ≤ r)
    (hp : ∀ i, average (clusterOr native (terms i)) ≤ 1/2)
    (regular : J → Prop) (adj : Fin n → Fin n → Prop) (useMask : Bool) (ℓ : ℕ)
    (w : J → ℝ) {M L p q g D W B δ : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hcap : ∀ i, 2 * ((terms i).powerset.erase ∅).card ≤ M)
    (hmass : (∑ i, ∑ U ∈ (terms i).powerset.erase ∅, ((2 : ℝ)^(clusterUnion native U).card)⁻¹) ≤ L)
    (hW : ∀ i, W ≤ w i) (hpq : p.HolderConjugate q) (hg : p < g)
    (hdeg : ∀ i, (((nativeDependencyEdges (fun i => clusterUnion native (terms i)) w).filter
      (fun e => e.1 = i)).card : ℝ) ≤ D*w i)
    (hgain : ∀ e ∈ nativeDependencyEdges (fun i => clusterUnion native (terms i)) w,
      ∀ U ∈ (terms e.1).powerset.erase ∅, ∀ V ∈ (terms e.2).powerset.erase ∅,
      g*w e.1 ≤ ((clusterUnion native U ∪ clusterUnion native V).card : ℝ))
    (hbig : Real.exp (L * (Real.exp ((r : ℝ) * (4*M)) - 1) / (r : ℝ)) ≤ B^4)
    (hsmall : let β := Real.log 2 * (g/p - 1)
      (Real.exp (L * (Real.exp ((r : ℝ) * ((4*q)*M)) - 1) / (r : ℝ)))^(1/q) *
        ((M^2 * D * (2/β) * Real.exp (-(β/2)*W)) * ∑ i, Real.exp (-(Real.log 2)*w i)) ≤ δ^4) :
    let S := fun i => clusterUnion native (terms i)
    let a := fun i => walshCoeff (centeredCluster native (terms i))
    let b := if useMask then (fun i => retainedRealModes (clusterCliqueKeep regular adj i) (a i)) else a
    average (fun x => clusterSlice (independentClusterSubsets S ℓ) b x ^ 4) ≤ B^4 ∧
    average (fun x => clusterSlice (dependentClusterSubsets S ℓ) b x ^ 4) ≤ δ^4 := by
  let S := fun i => clusterUnion native (terms i)
  let a := fun i => walshCoeff (centeredCluster native (terms i))
  let b := if useMask then (fun i => retainedRealModes (clusterCliqueKeep regular adj i) (a i)) else a
  let mask (i : J) (u : Cube (Fin n)) : ℂ := if useMask = true ∧ ¬clusterCliqueKeep regular adj i u then 0 else -1
  have hm (i : J) (u : Cube (Fin n)) : ‖mask i u‖ ≤ 1 := by unfold mask; split <;> simp
  have hcoeff (i : J) (u : Cube (Fin n)) : mask i u * (a i u : ℂ) = ((-b i u : ℝ) : ℂ) := by
    cases useMask <;> by_cases h : clusterCliqueKeep regular adj i u <;> simp [mask, b, h, retainedRealModes]
  have hpoly (F : Finset (Finset J)) (x : Cube (Fin n)) :
      clusterPolynomial F (fun i => complexWalshExpansion (fun u => mask i u * (a i u : ℂ))) x =
        (clusterSlice F b x : ℂ) := by
    simp only [hcoeff, clusterPolynomial, clusterSlice, complexWalshExpansion, realWalshExpansion,
      Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_neg, Complex.ofReal_mul,
      neg_mul, Finset.sum_neg_distrib]
  have hm' (F : Finset (Finset J)) :
      average (fun x => ‖clusterPolynomial F (fun i => complexWalshExpansion (fun u => mask i u * (a i u : ℂ))) x‖^4) =
        average (fun x => clusterSlice F b x ^ 4) := by
    have h₀ (x : Cube (Fin n)) : 0 ≤ clusterSlice F b x ^ 4 := by positivity
    simp only [hpoly, Complex.norm_real, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (h₀ _)]
  constructor
  · have h := maskedCluster_fourthMoment_le hr native terms hdisj hread hp mask hm
      (independentClusterSubsets S ℓ) hM hcap hmass
    change average (fun x => clusterSlice (independentClusterSubsets S ℓ) b x ^ 4) ≤ B^4
    rw [← hm']
    exact h.trans hbig
  · have h := dependent_maskedCluster_fourthMoment_le hr native terms hdisj hread hp mask hm
      (dependentClusterSubsets S ℓ) (nativeDependencyEdges S w)
      (fun e he => (Finset.mem_filter.mp he).2.1) (fun U hu => dependentClusterSubsets_has_edge S w ℓ U hu)
      w hM hD hcap hmass hW hpq hg hdeg hgain
    change average (fun x => clusterSlice (dependentClusterSubsets S ℓ) b x ^ 4) ≤ δ^4
    rw [← hm']
    exact h.trans hsmall

end
end LeanPapers.LowRankCuts
