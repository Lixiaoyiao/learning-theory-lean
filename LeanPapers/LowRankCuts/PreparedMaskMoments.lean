import LeanPapers.LowRankCuts.PreparedDNFFiber
import LeanPapers.LowRankCuts.DNFMaskParameters

/-! The B.8 moment budgets instantiated on the actual sparse active clusters. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]

/-- B.8 on both the exact and clique-masked cluster polynomials, with a
single width cutoff and common fourth-moment budgets across all fibers. -/
theorem sparseDNFFiber_mask_moments {r : ℕ} (hr : 0 < r) (C : N → Conjunction (Fin n)) (U : Finset N)
    (wmax : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (hΛ : dnfTermMass C U ≤ dnfDenseMass r γ) (adj : Fin n → Fin n → Prop) (useMask : Bool) :
    let W := dnfShortWidth r γ
    let S := fun i => (C i).support
    let long := longDNFTerms C W wmax
    let T := activeClusterTerms S long U (dnfCloseThreshold r)
    let support := fun i => clusterUnion C (T i)
    let reg := fun i => Disjoint (support i) (clusterUnion C (shortDNFTerms C U W))
    let coeff := fun i => walshCoeff (centeredCluster C (T i))
    let b := if useMask then (fun i => retainedRealModes (clusterCliqueKeep reg adj i) (coeff i)) else coeff
    average (fun x => clusterSlice (independentClusterSubsets support (dnfLongDegree r γ)) b x ^ 4) ≤
        dnfIndependentL4 r γ ^ 4 ∧
      average (fun x => clusterSlice (dependentClusterSubsets support (dnfLongDegree r γ)) b x ^ 4) ≤ (γ^5)^4 := by
  let W := dnfShortWidth r γ
  let S := fun i => (C i).support
  let long := longDNFTerms C W wmax
  let a := dnfCloseThreshold r
  let J := ↥(activeLongPartition S long U a)
  letI : DecidableEq J := fun i j => Classical.propDecidable (i=j)
  let T := activeClusterTerms S long U a
  let support (i : J) := clusterUnion C (T i)
  let w (i : J) := activeClusterWidth S long U a i
  let reg (i : J) := Disjoint (support i) (clusterUnion C (shortDNFTerms C U W))
  have ha := dnfCloseThreshold_budget r
  have hW := dnfShortWidth_ge r γ
  have hmin (j : N) (hj : j ∈ long) : W ≤ (S j).card ∧ (S j).card ≤ wmax := (Finset.mem_filter.mp hj).2
  have hpos (j : N) (hj : j ∈ long) : (S j).Nonempty :=
    Finset.card_pos.mp ((Nat.zero_lt_succ r).trans_le (hW.trans (hmin j hj).1))
  have hcard (i : J) : (T i).card ≤ r :=
    activeClusterTerms_card_le S long U r ha.1.le ha.2.2 hpos hread i
  have hdis : ∀ i j : J, i ≠ j → Disjoint (T i) (T j) := activeClusterTerms_disjoint S long U a
  have hrd (v : Fin n) : ((Finset.univ.biUnion T).filter (fun i => v ∈ (C i).support)).card ≤ r :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hread v)
  have hpro : ∀ i : J, average (clusterOr C (T i)) ≤ 1/2 :=
    activeCluster_probability_le_half C long U r W hW (fun j hj => (hmin j hj).1) hread
  have hwidth (i : J) : ((support i).card:ℝ) ≤ (dnfClusterWidthFactor r:ℝ)*w i := by
    refine (activeClusterUnion_width_le S long U r ha.1.le ha.2.2 hpos hread i).trans ?_
    have h : (1+a)^r ≤ (2:ℝ)^r := pow_le_pow_left₀ (by dsimp [a]; linarith [ha.1]) (by dsimp [a]; linarith [ha.2.1]) _
    unfold dnfClusterWidthFactor
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)) (Nat.cast_nonneg _)
  have hcap (i : J) : 2 * ((T i).powerset.erase ∅).card ≤ dnfEnvelopeNorm r := by
    have h : ((T i).powerset.erase ∅).card ≤ 2^r :=
      (Finset.card_le_card (Finset.erase_subset _ _)).trans ((Finset.card_powerset _).le.trans
        (Nat.pow_le_pow_right (by decide) (hcard i)))
    unfold dnfEnvelopeNorm
    exact_mod_cast Nat.mul_le_mul_left 2 h
  have hwMass : (∑ i : J, dyadicMass (w i)) ≤ dnfDenseMass r γ :=
    (activeWidths_mass_le S long U a).trans hΛ
  have hmass : (∑ i : J, ∑ V ∈ (T i).powerset.erase ∅, ((2:ℝ)^(clusterUnion C V).card)⁻¹) ≤
      dnfEnvelopeMass r γ := by
    change (∑ i : J, ∑ V ∈ (T i).powerset.erase ∅, dyadicMass (clusterUnion C V).card) ≤ _
    unfold dnfEnvelopeMass
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      cluster_envelope_mass_le_minWidth C (T i) (hcard i) (fun v hv => activeClusterWidth_le S long U a i hv))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hwMass (by positivity)
  have hWmin (i : J) : (W:ℝ) ≤ w i := by
    exact_mod_cast (activeClusterWidth_interval S long U a i hmin).1
  have hdeg (i : J) :
      (((nativeDependencyEdges support (fun j => (w j:ℝ))).filter (fun e => e.1 = i)).card:ℝ) ≤
        dnfDependencyDegreeFactor r*w i := by
    have hh := nativeDependencyEdges_degree support (fun j => (w j:ℝ)) r
      (fun v => (clusterUnion_read_le C T hdis v).trans (hrd v)) i
    have hs : (r:ℝ)*(support i).card ≤ (r:ℝ)*((dnfClusterWidthFactor r:ℝ)*w i) :=
      mul_le_mul_of_nonneg_left (hwidth i) (Nat.cast_nonneg r)
    have hn : (((nativeDependencyEdges support (fun j => (w j:ℝ))).filter (fun e => e.1 = i)).card:ℝ) ≤
        (r:ℝ)*(support i).card := by exact_mod_cast hh
    simpa only [dnfDependencyDegreeFactor, Nat.cast_mul, mul_assoc] using hn.trans hs
  have hgain (e : J × J) (he : e ∈ nativeDependencyEdges support (fun j => (w j:ℝ)))
      (V : Finset N) (hV : V ∈ (T e.1).powerset.erase ∅)
      (V' : Finset N) (hV' : V' ∈ (T e.2).powerset.erase ∅) :
      dnfUnionGain r*w e.1 ≤ ((clusterUnion C V ∪ clusterUnion C V').card:ℝ) := by
    have hed := (Finset.mem_filter.mp he).2
    have hreal : (w e.1:ℝ) ≤ (w e.2:ℝ) := hed.2.2
    have hw : w e.1 ≤ w e.2 := by exact_mod_cast hreal
    exact activeEnvelope_union_gain S long U ha.1.le e.1 e.2 hed.1 hw hV hV'
  have hsmall :
      (Real.exp (dnfEnvelopeMass r γ * (Real.exp ((r:ℝ)*(4*dnfMomentQ r*dnfEnvelopeNorm r))-1)/(r:ℝ)))^(1/dnfMomentQ r) *
        ((dnfEnvelopeNorm r ^ 2 * (dnfDependencyDegreeFactor r:ℝ) * (2/dnfMaskDecay r) *
          Real.exp (-(dnfMaskDecay r/2)*(W:ℝ))) * ∑ i : J, Real.exp (-(Real.log 2)*(w i:ℝ))) ≤ (γ^5)^4 := by
    have hmart (v : ℕ) : Real.exp (-(Real.log 2)*(v:ℝ)) = dyadicMass v := by
      rw [show -(Real.log 2)*(v:ℝ) = -((v:ℝ)*Real.log 2) by ring, Real.exp_neg,
        exp_log_two_width, dyadicMass]
    simp_rw [hmart]
    have h := dnfDependent_budget r hγ hγ₁
    rw [show (γ^5)^4 = γ^20 by ring]
    refine le_trans ?_ h
    have ha' : 0 ≤ 2/dnfMaskDecay r := div_nonneg zero_le_two (dnfMoment_exponents r).2.2.le
    have hb : 0 ≤ (Real.exp (dnfEnvelopeMass r γ *
        (Real.exp ((r:ℝ)*(4*dnfMomentQ r*dnfEnvelopeNorm r))-1)/(r:ℝ)))^(1/dnfMomentQ r) :=
      Real.rpow_nonneg (Real.exp_pos _).le _
    have he := mul_le_mul_of_nonneg_left hwMass (show 0 ≤ (Real.exp (dnfEnvelopeMass r γ *
        (Real.exp ((r:ℝ)*(4*dnfMomentQ r*dnfEnvelopeNorm r))-1)/(r:ℝ)))^(1/dnfMomentQ r) *
        (dnfEnvelopeNorm r ^ 2 * (dnfDependencyDegreeFactor r:ℝ) * (2/dnfMaskDecay r) *
          Real.exp (-(dnfMaskDecay r/2)*(W:ℝ))) from by positivity)
    unfold dnfDependentPrefactor
    convert he using 1 <;> ring
  dsimp only
  exact nativeCliqueSlice_moment_budgets hr C T hdis hrd hpro reg adj useMask (dnfLongDegree r γ)
    (fun i => (w i:ℝ)) (D := (dnfDependencyDegreeFactor r:ℝ)) (by unfold dnfEnvelopeNorm; positivity) (Nat.cast_nonneg _) hcap hmass hWmin
    (dnfMoment_exponents r).1 (dnfMoment_exponents r).2.1 hdeg hgain
    (dnfIndependentL4_exact r γ).le hsmall

end
end LeanPapers.LowRankCuts
