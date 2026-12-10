import LeanPapers.LowRankCuts.PreparedMaskMoments

/-! One common sparse/dense comparator construction on all head fibers. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]

def preparedDNFTerms (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) : Finset N :=
  let V := trimmedDNFTerms C U (dnfWidthCutoff (Fintype.card N) γ)
  if dnfTermMass C V ≤ dnfDenseMass r γ then V else ∅

def preparedDNFActiveClusters (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) :
    Finset (Finset N) :=
  activeLongPartition (fun i => (C i).support)
    (longDNFTerms C (dnfShortWidth r γ) (dnfWidthCutoff (Fintype.card N) γ))
    (preparedDNFTerms C U r γ) (dnfCloseThreshold r)

def preparedDNFClusterTerms (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (i : ↥(preparedDNFActiveClusters C U r γ)) : Finset N :=
  activeClusterTerms (fun i => (C i).support)
    (longDNFTerms C (dnfShortWidth r γ) (dnfWidthCutoff (Fintype.card N) γ))
    (preparedDNFTerms C U r γ) (dnfCloseThreshold r) i

def preparedDNFShortTerms (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) : Finset N :=
  shortDNFTerms C (preparedDNFTerms C U r γ) (dnfShortWidth r γ)

def preparedDNFScale (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) : ℝ :=
  let V := trimmedDNFTerms C U (dnfWidthCutoff (Fintype.card N) γ)
  if dnfTermMass C V ≤ dnfDenseMass r γ then nativeClusterScale C (preparedDNFClusterTerms C U r γ)
  else 0

def preparedDNFApproximation (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) :
    Cube (Fin n) → ℝ :=
  fiberClusterApproximant (dnfLongDegree r γ) (preparedDNFScale C U r γ)
    (shortConjunctionPolynomial (fun i : ↥(preparedDNFShortTerms C U r γ) => C i.val) (dnfShortDegree r γ))
    (fun i => walshCoeff (centeredCluster C (preparedDNFClusterTerms C U r γ i)))

omit [DecidableEq N] in
theorem preparedDNFTerms_mass (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    dnfTermMass C (preparedDNFTerms C U r γ) ≤ dnfDenseMass r γ := by
  unfold preparedDNFTerms
  dsimp only
  split
  · assumption
  · simpa only [dnfTermMass, Finset.sum_empty] using dnfDenseMass_nonneg r hγ hγ₁

theorem preparedDNFScale_bounds (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r) :
    0 ≤ preparedDNFScale C U r γ ∧ preparedDNFScale C U r γ ≤ 1 := by
  unfold preparedDNFScale
  dsimp only
  split
  · apply nativeClusterScale_bounds
    apply activeCluster_probability_le_half C _ _ r (dnfShortWidth r γ) (dnfShortWidth_ge r γ) _ hread
    intro i hi
    exact (Finset.mem_filter.mp hi).2.1
  · norm_num

set_option maxHeartbeats 1500000 in
theorem preparedDNFApproximation_error {r : ℕ} (hr : 0 < r) (C : N → Conjunction (Fin n))
    (U : Finset N) (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    l2Norm (fun x => preparedDNFApproximation C U r γ x - dnfSign U (fun i => (C i).holds) x) ≤
      6*γ^5 + 2*γ^6 := by
  let W := dnfShortWidth r γ
  let wmax := dnfWidthCutoff (Fintype.card N) γ
  let V := trimmedDNFTerms C U wmax
  let f := dnfSign U (fun i => (C i).holds)
  let f₀ := dnfSign V (fun i => (C i).holds)
  let c := preparedDNFApproximation C U r γ
  have htrim : l2Norm (fun x => f₀ x-f x) ≤ 2*γ^6 := by
    rw [l2Norm_sub_comm]
    have h := dnfWidthCutoff_budget (Fintype.card N) hγ
    have hM := (mul_le_mul_of_nonneg_right (show (U.card:ℝ) ≤ Fintype.card N by
      exact_mod_cast Finset.card_le_univ U) (dyadicMass_pos wmax).le).trans h
    exact width_trimming_at_budget U C wmax hM
  have hnear : l2Norm (fun x => c x-f₀ x) ≤ 6*γ^5 := by
    by_cases hmass : dnfTermMass C V ≤ dnfDenseMass r γ
    · have h := sparseDNFFiber_unmasked_error hr C V (dnfShortWidth_ge r γ)
        (fun i hi => (Finset.mem_filter.mp hi).2) hread hγ hγ₁ hmass
      have hactive : preparedDNFTerms C U r γ = V := if_pos hmass
      have hscale : preparedDNFScale C U r γ = nativeClusterScale C (preparedDNFClusterTerms C U r γ) := if_pos hmass
      dsimp only at h
      let unmasked (P : Finset N) :=
        let T := activeClusterTerms (fun i => (C i).support) (longDNFTerms C W wmax) P (dnfCloseThreshold r)
        fiberClusterApproximant (dnfLongDegree r γ) (nativeClusterScale C T)
          (shortConjunctionPolynomial (fun i : ↥(shortDNFTerms C P W) => C i.val) (dnfShortDegree r γ))
          (fun i => walshCoeff (centeredCluster C (T i)))
      have hform : c = unmasked (preparedDNFTerms C U r γ) :=
        congrArg (fun a₀ => fiberClusterApproximant (dnfLongDegree r γ) a₀
          (shortConjunctionPolynomial (fun i : ↥(preparedDNFShortTerms C U r γ) => C i.val) (dnfShortDegree r γ))
          (fun i => walshCoeff (centeredCluster C (preparedDNFClusterTerms C U r γ i)))) hscale
      rw [hform, hactive]
      exact h
    · have hscale : preparedDNFScale C U r γ = 0 := if_neg hmass
      have he : c = fun _ => 1 := by
        funext x
        simp only [c, preparedDNFApproximation, fiberClusterApproximant, hscale, mul_zero, zero_mul, sub_zero]
      rw [he, l2Norm_sub_comm]
      exact (denseDNFFiber_error hr C V hread hγ (le_of_not_ge hmass)).trans (by nlinarith [pow_nonneg hγ.le 5])
  change l2Norm (fun x => c x-f x) ≤ _
  have he : (fun x => c x-f x) = fun x => (c x-f₀ x)+(f₀ x-f x) := by funext x; ring
  rw [he]
  exact (l2Norm_add_le _ _).trans (add_le_add hnear htrim)

end
end LeanPapers.LowRankCuts
