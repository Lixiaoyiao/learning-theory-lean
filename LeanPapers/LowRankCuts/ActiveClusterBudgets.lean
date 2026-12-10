import LeanPapers.LowRankCuts.ActiveLongClusters

/-! Finite budgets for the actual active clusters of a read-bounded comparator. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

def dnfCloseThreshold (r : ℕ) : ℝ := (2^(r+1)*((r:ℝ)+1))⁻¹

theorem dnfCloseThreshold_budget (r : ℕ) :
    0 < dnfCloseThreshold r ∧ dnfCloseThreshold r ≤ 1 ∧
      (r:ℝ)*dnfCloseThreshold r*(1+dnfCloseThreshold r)^r < 1 := by
  unfold dnfCloseThreshold
  have h₂ : (1:ℝ) ≤ 2^(r+1) := one_le_pow₀ (by norm_num)
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have hu : (1:ℝ) ≤ 2^(r+1)*((r:ℝ)+1) := by
    exact one_le_mul_of_one_le_of_one_le h₂ (by linarith)
  have hp : (0:ℝ) < 2^(r+1)*((r:ℝ)+1) := by positivity
  have ha := inv_le_one_of_one_le₀ hu
  refine ⟨inv_pos.mpr hp, ha, ?_⟩
  calc
    _ ≤ (r:ℝ)*(2^(r+1)*((r:ℝ)+1))⁻¹*(2:ℝ)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) r) (by positivity)
    _ < _ := by
      rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc]
      apply (div_lt_one₀ hp).mpr
      rw [pow_succ']
      have h := mul_pos (show (0:ℝ) < (r:ℝ)+2 by positivity) (show (0:ℝ) < 2^r by positivity)
      nlinarith

variable {I J : Type*} [DecidableEq I] [Fintype J]

/-- A read bound controls how many cluster supports meet any test set. -/
theorem read_incidence_count_le (S : J → Finset I) (P : Finset I) (r : ℕ)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r) :
    (Finset.univ.filter (fun i => ¬Disjoint (S i) P)).card ≤ r*P.card := by
  let F (v : I) := Finset.univ.filter (fun i => v ∈ S i)
  have hs : (Finset.univ.filter (fun i => ¬Disjoint (S i) P)) ⊆ P.biUnion F := by
    intro i hi
    obtain ⟨v,hv,hp⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨v,hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  calc
    _ ≤ (P.biUnion F).card := Finset.card_le_card hs
    _ ≤ ∑ v ∈ P, (F v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ P, r := Finset.sum_le_sum (fun v _ => hread v)
    _ = _ := by simp [Nat.mul_comm]

theorem nativeDependencyEdges_degree {n : ℕ} (S : J → Finset (Fin n)) (w : J → ℝ) (r : ℕ)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r) (i : J) :
    ((nativeDependencyEdges S w).filter (fun e => e.1 = i)).card ≤ r*(S i).card := by
  refine (Finset.card_le_card_of_injOn (fun e : J × J => e.2)
    (t := Finset.univ.filter (fun j => ¬Disjoint (S j) (S i))) ?_ ?_).trans
    (read_incidence_count_le S (S i) r hread)
  · intro e he
    obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
    have h := (Finset.mem_filter.mp he).2.2.1
    rw [he'] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hj => h hj.symm⟩
  · intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he

variable {n : ℕ} {N : Type*} [DecidableEq N]

omit [DecidableEq N] in
theorem clusterOr_is_bit (C : N → Conjunction (Fin n)) (U : Finset N) (x : Cube (Fin n)) :
    clusterOr C U x = 0 ∨ clusterOr C U x = 1 := by
  unfold clusterOr indicator
  split <;> simp

omit [DecidableEq N] in
theorem clusterOr_dependsOn (C : N → Conjunction (Fin n)) (U : Finset N) :
    CubeDependsOn (clusterUnion C U) (clusterOr C U) := by
  intro x y h
  have he : ∀ i ∈ U, (C i).holds x ↔ (C i).holds y := by
    intro i hi
    constructor
    · intro hx v hv
      exact (h v (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)).symm.trans (hx v hv)
    · intro hy v hv
      exact (h v (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)).trans (hy v hv)
  have hab : (∃ i ∈ U, (C i).holds x) ↔ (∃ i ∈ U, (C i).holds y) :=
    ⟨fun ⟨i,hi,hix⟩ => ⟨i,hi,(he i hi).mp hix⟩,
      fun ⟨i,hi,hiy⟩ => ⟨i,hi,(he i hi).mpr hiy⟩⟩
  by_cases hp : ∃ i ∈ U, (C i).holds x
  · simp only [clusterOr, indicator, if_pos hp, if_pos (hab.mp hp)]
  · simp only [clusterOr, indicator, if_neg hp, if_neg (mt hab.mpr hp)]

omit [DecidableEq N] in
theorem clusterOr_mass_le_terms (C : N → Conjunction (Fin n)) (U : Finset N) :
    average (clusterOr C U) ≤ ∑ i ∈ U, dyadicMass (C i).support.card := by
  have hp (x : Cube (Fin n)) :
      clusterOr C U x ≤ ∑ i ∈ U, indicator (C i).holds x := by
    unfold clusterOr
    by_cases hx : ∃ i ∈ U, (C i).holds x
    · obtain ⟨i,hi,hix⟩ := hx
      rw [indicator, if_pos ⟨i,hi,hix⟩]
      have hb := Finset.single_le_sum (f := fun j => indicator (C j).holds x)
        (fun j _ => by change 0 ≤ indicator (C j).holds x; unfold indicator; split <;> norm_num) hi
      simpa only [indicator, if_pos hix] using hb
    · rw [indicator, if_neg hx]
      exact Finset.sum_nonneg (fun _ _ => by unfold indicator; split <;> norm_num)
  simpa only [average_finset_sum, conjunction_mass, dyadicMass] using average_mono hp

theorem cluster_activation_mass_le {K : Type*} [Fintype K]
    (C : N → Conjunction (Fin n)) (terms : K → Finset N)
    (hdis : ∀ i j, i ≠ j → Disjoint (terms i) (terms j))
    (active : Finset N) (hsub : ∀ i, terms i ⊆ active) :
    (∑ i, average (clusterOr C (terms i))) ≤ ∑ t ∈ active, dyadicMass (C t).support.card := by
  calc
    _ ≤ ∑ i, ∑ t ∈ terms i, dyadicMass (C t).support.card :=
      Finset.sum_le_sum (fun i _ => clusterOr_mass_le_terms C (terms i))
    _ = ∑ t ∈ Finset.univ.biUnion terms, dyadicMass (C t).support.card := by
      symm
      exact Finset.sum_biUnion (fun i _ j _ hij => hdis i j hij)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
      exact hsub j hj) (fun _ _ _ => (dyadicMass_pos _).le)

omit [DecidableEq N] in
theorem cluster_activation_le_minWidth (C : N → Conjunction (Fin n)) (U : Finset N)
    {r w : ℕ} (hcard : U.card ≤ r) (hw : ∀ t ∈ U, w ≤ (C t).support.card) :
    average (clusterOr C U) ≤ r*dyadicMass w := by
  calc
    _ ≤ ∑ i ∈ U, dyadicMass (C i).support.card := clusterOr_mass_le_terms C U
    _ ≤ ∑ _i ∈ U, dyadicMass w := Finset.sum_le_sum (fun i hi => dyadicMass_antitone (hw i hi))
    _ = (U.card:ℝ)*dyadicMass w := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (dyadicMass_pos w).le

theorem cluster_envelope_mass_le_minWidth (C : N → Conjunction (Fin n)) (U : Finset N)
    {r w : ℕ} (hcard : U.card ≤ r) (hw : ∀ t ∈ U, w ≤ (C t).support.card) :
    (∑ V ∈ U.powerset.erase ∅, dyadicMass (clusterUnion C V).card) ≤ 2^r*dyadicMass w := by
  have hV (V : Finset N) (hV : V ∈ U.powerset.erase ∅) : w ≤ (clusterUnion C V).card := by
    obtain ⟨hne,hsub⟩ := Finset.mem_erase.mp hV
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact (hw i (Finset.mem_powerset.mp hsub hi)).trans
      (Finset.card_le_card (fun v hv => Finset.mem_biUnion.mpr ⟨i,hi,hv⟩))
  calc
    _ ≤ ∑ _V ∈ U.powerset.erase ∅, dyadicMass w :=
      Finset.sum_le_sum (fun V hV' => dyadicMass_antitone (hV V hV'))
    _ = ((U.powerset.erase ∅).card:ℝ)*dyadicMass w := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      have hb : (U.powerset.erase ∅).card ≤ 2^r :=
        (Finset.card_le_card (Finset.erase_subset _ _)).trans
          ((Finset.card_powerset U).le.trans (Nat.pow_le_pow_right (by decide) hcard))
      exact_mod_cast hb) (dyadicMass_pos w).le

theorem dyadicMass_read_cutoff (r W : ℕ) (hW : r+1 ≤ W) :
    (r:ℝ)*dyadicMass W ≤ 1/2 := by
  refine (mul_le_mul_of_nonneg_left (dyadicMass_antitone hW) (Nat.cast_nonneg r)).trans ?_
  unfold dyadicMass
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(r+1))).mpr
  rw [pow_succ]
  have hpow : (r:ℝ) ≤ 2^r := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2) (n := r))
  linarith

theorem activeCluster_probability_le_half [Fintype N] (C : N → Conjunction (Fin n))
    (long active : Finset N) (r W : ℕ) (hW : r+1 ≤ W)
    (hmin : ∀ i ∈ long, W ≤ (C i).support.card)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (i : ↥(activeLongPartition (fun i => (C i).support) long active (dnfCloseThreshold r))) :
    average (clusterOr C (activeClusterTerms (fun i => (C i).support) long active (dnfCloseThreshold r) i)) ≤ 1/2 := by
  let S := fun i => (C i).support
  let a := dnfCloseThreshold r
  let T := activeClusterTerms S long active a
  have ha := dnfCloseThreshold_budget r
  have hpos (j : N) (hj : j ∈ long) : (S j).Nonempty :=
    Finset.card_pos.mp ((Nat.zero_lt_succ r).trans_le (hW.trans (hmin j hj)))
  have hcard := activeClusterTerms_card_le S long active r ha.1.le ha.2.2 hpos hread i
  refine (cluster_activation_le_minWidth C (T i) hcard (w := W) (fun t ht => hmin t ?_)).trans
    (dyadicMass_read_cutoff r W hW)
  exact (Finset.mem_inter.mp (activeClusterTerms_subset S long active a i ht)).1

end
end LeanPapers.LowRankCuts
