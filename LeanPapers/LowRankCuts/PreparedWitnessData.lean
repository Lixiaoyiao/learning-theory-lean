import LeanPapers.LowRankCuts.PreparedDNFGoodFiber
import LeanPapers.LowRankCuts.FiberClusterReindex

/-! Uniform cardinality and support bounds for the actual prepared witness. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]

abbrev PreparedCluster (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) :=
  ↥(preparedDNFActiveClusters C U r γ)

abbrev PreparedExceptional (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) :=
  {j : PreparedCluster C U r γ // ¬ preparedDNFRegular C U r γ j}

abbrev PreparedRegular (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) :=
  {j : PreparedCluster C U r γ // preparedDNFRegular C U r γ j}

def preparedClusterWidth (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) :
    PreparedCluster C U r γ → ℕ :=
  activeClusterWidth (fun i => (C i).support)
    (longDNFTerms C (dnfShortWidth r γ) (dnfWidthCutoff (Fintype.card N) γ))
    (preparedDNFTerms C U r γ) (dnfCloseThreshold r)

def preparedShortCount (r : ℕ) (γ : ℝ) : ℕ :=
  ⌈dnfDenseMass r γ * (2:ℝ)^dnfShortWidth r γ⌉₊

def preparedExceptionCount (r : ℕ) (γ : ℝ) : ℕ :=
  r * dnfShortWidth r γ * preparedShortCount r γ

theorem preparedCluster_width_min (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (i : PreparedCluster C U r γ) (t : N) (ht : t ∈ preparedDNFClusterTerms C U r γ i) :
    preparedClusterWidth C U r γ i ≤ (C t).support.card :=
  activeClusterWidth_le _ _ _ _ i ht

theorem preparedCluster_width_mass (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (∑ i, dyadicMass (preparedClusterWidth C U r γ i)) ≤ dnfDenseMass r γ :=
  (activeWidths_mass_le (fun i => (C i).support)
    (longDNFTerms C (dnfShortWidth r γ) (dnfWidthCutoff (Fintype.card N) γ))
    (preparedDNFTerms C U r γ) _).trans (preparedDNFTerms_mass C U r hγ hγ₁)

theorem preparedClusterTerms_nonempty (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (i : PreparedCluster C U r γ) : (preparedDNFClusterTerms C U r γ i).Nonempty :=
  activeClusterTerms_nonempty _ _ _ _ i

theorem preparedClusterTerms_disjoint (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (i j : PreparedCluster C U r γ) (hij : i ≠ j) :
    Disjoint (preparedDNFClusterTerms C U r γ i) (preparedDNFClusterTerms C U r γ j) :=
  activeClusterTerms_disjoint _ _ _ _ i j hij

theorem preparedClusterTerms_card (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (i : PreparedCluster C U r γ) : (preparedDNFClusterTerms C U r γ i).card ≤ r := by
  let S := fun i => (C i).support
  let W := dnfShortWidth r γ
  let long := longDNFTerms C W (dnfWidthCutoff (Fintype.card N) γ)
  have hpos (t : N) (ht : t ∈ long) : (S t).Nonempty :=
    Finset.card_pos.mp ((Nat.zero_lt_succ r).trans_le
      ((dnfShortWidth_ge r γ).trans (Finset.mem_filter.mp ht).2.1))
  have ha := dnfCloseThreshold_budget r
  exact activeClusterTerms_card_le S long (preparedDNFTerms C U r γ) r ha.1.le ha.2.2 hpos hread i

theorem preparedClusterOr_probability (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (i : PreparedCluster C U r γ) :
    average (clusterOr C (preparedDNFClusterTerms C U r γ i)) ≤ 1/2 :=
  activeCluster_probability_le_half C _ _ r (dnfShortWidth r γ) (dnfShortWidth_ge r γ)
    (fun _ ht => (Finset.mem_filter.mp ht).2.1) hread i

theorem preparedClusterOr_support_width (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (i : PreparedCluster C U r γ) :
    (clusterUnion C (preparedDNFClusterTerms C U r γ i)).card ≤
      dnfClusterWidthFactor r * preparedClusterWidth C U r γ i := by
  let W := dnfShortWidth r γ
  let long := longDNFTerms C W (dnfWidthCutoff (Fintype.card N) γ)
  have ha := dnfCloseThreshold_budget r
  have hpos (t : N) (ht : t ∈ long) : (C t).support.Nonempty :=
    Finset.card_pos.mp ((Nat.zero_lt_succ r).trans_le
      ((dnfShortWidth_ge r γ).trans (Finset.mem_filter.mp ht).2.1))
  have h := activeClusterUnion_width_le (fun i => (C i).support) long (preparedDNFTerms C U r γ)
    r ha.1.le ha.2.2 hpos hread i
  have hpow : (1+dnfCloseThreshold r)^r ≤ (2:ℝ)^r := pow_le_pow_left₀ (by linarith [ha.1]) (by linarith [ha.2.1]) _
  have hf : ((clusterUnion C (preparedDNFClusterTerms C U r γ i)).card:ℝ) ≤
      (dnfClusterWidthFactor r:ℝ) * preparedClusterWidth C U r γ i := h.trans (by
    unfold dnfClusterWidthFactor preparedClusterWidth
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg r)) (Nat.cast_nonneg _))
  exact_mod_cast hf

theorem preparedClusterOr_read (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r) (v : Fin n) :
    (Finset.univ.filter (fun i : PreparedCluster C U r γ =>
      v ∈ clusterUnion C (preparedDNFClusterTerms C U r γ i))).card ≤ r :=
  (clusterUnion_read_le C (preparedDNFClusterTerms C U r γ)
    (preparedClusterTerms_disjoint C U r γ) v).trans
    ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hread v))

theorem preparedCluster_card (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) :
    Fintype.card (PreparedCluster C U r γ) ≤ Fintype.card N := by
  choose chooseTerm hmem using preparedClusterTerms_nonempty C U r γ
  apply Fintype.card_le_of_injective chooseTerm
  intro i j he
  by_contra hne
  exact Finset.disjoint_left.mp (preparedClusterTerms_disjoint C U r γ i j hne)
    (hmem i) (he ▸ hmem j)

theorem preparedShort_card (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (preparedDNFShortTerms C U r γ).card ≤ preparedShortCount r γ := by
  have h := short_term_count (preparedDNFTerms C U r γ) C (dnfShortWidth r γ)
  simp only [conjunction_mass] at h
  have hh := mul_le_mul_of_nonneg_right (preparedDNFTerms_mass C U r hγ hγ₁)
    (show 0 ≤ (2:ℝ)^dnfShortWidth r γ by positivity)
  have hb : ((preparedDNFShortTerms C U r γ).card:ℝ) ≤ (preparedShortCount r γ:ℝ) :=
    (h.trans hh).trans (Nat.le_ceil _)
  exact_mod_cast hb

theorem preparedException_card (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r) :
    Fintype.card (PreparedExceptional C U r γ) ≤ preparedExceptionCount r γ := by
  let P := clusterUnion C (preparedDNFShortTerms C U r γ)
  let S := fun i : PreparedCluster C U r γ => clusterUnion C (preparedDNFClusterTerms C U r γ i)
  have hP : P.card ≤ dnfShortWidth r γ * preparedShortCount r γ := by
    calc
      _ ≤ ∑ i ∈ preparedDNFShortTerms C U r γ, (C i).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ preparedDNFShortTerms C U r γ, dnfShortWidth r γ :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
      _ = dnfShortWidth r γ * (preparedDNFShortTerms C U r γ).card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (preparedShort_card C U r hγ hγ₁)
  have hE := read_incidence_count_le S P r (preparedClusterOr_read C U r γ hread)
  have he : Fintype.card (PreparedExceptional C U r γ) =
      (Finset.univ.filter (fun i => ¬Disjoint (S i) P)).card :=
    Fintype.card_of_subtype _ (fun _ => by simp [preparedDNFRegular,S,P])
  rw [he]
  exact hE.trans (by unfold preparedExceptionCount; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hP)

omit [DecidableEq N] in
theorem preparedShort_fourth_le (C : N → Conjunction (Fin n)) (U : Finset N) {r : ℕ} (hr : 0 < r) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r) :
    let short := fun i : ↥(preparedDNFShortTerms C U r γ) => C i.val
    average (fun x => ((∏ i, (1-indicator (short i).holds x)) -
      shortConjunctionPolynomial short (dnfShortDegree r γ) x)^4) ≤ 1 := by
  let A := ↥(preparedDNFShortTerms C U r γ)
  let short (i : A) := C i.val
  have hsum : (∑ i, dyadicMass (short i).support.card) ≤ dnfDenseMass r γ := by
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach _ (fun i => dyadicMass (C i).support.card)).le.trans
      ((dnfTermMass_mono C (Finset.filter_subset _ _)).trans (preparedDNFTerms_mass C U r hγ hγ₁))
  have hrd (v : Fin n) : (Finset.univ.filter (fun i => v ∈ (short i).support)).card ≤ r :=
    (Finset.card_le_card_of_injOn (fun i : A => i.val) (t := Finset.univ.filter (fun i => v ∈ (C i).support))
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩)
      Subtype.val_injective.injOn).trans (hread v)
  exact (dnfShortDegree_fourth hr short hrd hγ hsum).trans (by simpa using pow_le_pow_left₀ hγ.le hγ₁ 20)

end
end LeanPapers.LowRankCuts
