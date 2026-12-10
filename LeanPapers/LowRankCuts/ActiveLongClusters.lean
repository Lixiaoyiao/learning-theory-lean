import LeanPapers.LowRankCuts.StaticLongClusters
import LeanPapers.LowRankCuts.NativeMaskMoments

/-! Actual active long clusters and their geometric and activation budgets. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {N : Type*} [DecidableEq N]

def activeLongPartition (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ) :
    Finset (Finset N) :=
  (staticLongPartition S long a).filter (fun U => (U ∩ active).Nonempty)

def activeClusterTerms (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C : ↥(activeLongPartition S long active a)) : Finset N := C.val ∩ active

theorem activeClusterTerms_nonempty (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C : ↥(activeLongPartition S long active a)) : (activeClusterTerms S long active a C).Nonempty :=
  (Finset.mem_filter.mp C.property).2

theorem activeClusterTerms_subset (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C : ↥(activeLongPartition S long active a)) : activeClusterTerms S long active a C ⊆ long ∩ active :=
  fun _ hi => Finset.mem_inter.mpr
    ⟨staticLongPartition_subset S long a (Finset.mem_filter.mp C.property).1 (Finset.mem_inter.mp hi).1,
      (Finset.mem_inter.mp hi).2⟩

theorem activeLongPartition_cover (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ) :
    (Finset.univ.biUnion (activeClusterTerms S long active a)) = long ∩ active := by
  ext i
  constructor
  · intro hi
    obtain ⟨C,_,hC⟩ := Finset.mem_biUnion.mp hi
    exact activeClusterTerms_subset S long active a C hC
  · intro hi
    have hh : i ∈ (staticLongPartition S long a).biUnion id := by
      rw [staticLongPartition_cover]
      exact (Finset.mem_inter.mp hi).1
    obtain ⟨C,hC,hiC⟩ := Finset.mem_biUnion.mp hh
    have ha : i ∈ C ∩ active := Finset.mem_inter.mpr ⟨hiC,(Finset.mem_inter.mp hi).2⟩
    exact Finset.mem_biUnion.mpr ⟨⟨C,Finset.mem_filter.mpr ⟨hC,⟨i,ha⟩⟩⟩,Finset.mem_univ _,ha⟩

theorem activeClusterTerms_disjoint (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C D : ↥(activeLongPartition S long active a)) (hne : C ≠ D) :
    Disjoint (activeClusterTerms S long active a C) (activeClusterTerms S long active a D) := by
  apply Disjoint.mono (Finset.inter_subset_left (s₁ := C.val)) (Finset.inter_subset_left (s₁ := D.val))
  exact staticLongPartition_disjoint S long a (Finset.mem_filter.mp C.property).1
    (Finset.mem_filter.mp D.property).1 (fun h => hne (Subtype.ext h))

private def activeMinTerm (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C : ↥(activeLongPartition S long active a)) : N :=
  Classical.choose ((activeClusterTerms S long active a C).exists_min_image
      (fun i => (S i).card) (activeClusterTerms_nonempty S long active a C))

private theorem activeMinTerm_mem (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C : ↥(activeLongPartition S long active a)) :
    activeMinTerm S long active a C ∈ activeClusterTerms S long active a C :=
  (Classical.choose_spec ((activeClusterTerms S long active a C).exists_min_image
      (fun i => (S i).card) (activeClusterTerms_nonempty S long active a C))).1

def activeClusterWidth (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C : ↥(activeLongPartition S long active a)) : ℕ :=
  (S (activeMinTerm S long active a C)).card

theorem activeClusterWidth_le (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C : ↥(activeLongPartition S long active a)) {i : N} (hi : i ∈ activeClusterTerms S long active a C) :
    activeClusterWidth S long active a C ≤ (S i).card :=
  (Classical.choose_spec ((activeClusterTerms S long active a C).exists_min_image
      (fun i => (S i).card) (activeClusterTerms_nonempty S long active a C))).2 i hi

theorem activeClusterWidth_interval (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ)
    (C : ↥(activeLongPartition S long active a)) {W wmax : ℕ}
    (hwidth : ∀ i ∈ long, W ≤ (S i).card ∧ (S i).card ≤ wmax) :
    W ≤ activeClusterWidth S long active a C ∧ activeClusterWidth S long active a C ≤ wmax :=
  hwidth _ (Finset.mem_inter.mp (activeClusterTerms_subset S long active a C (activeMinTerm_mem S long active a C))).1

theorem activeWidths_mass_le (S : N → Finset (Fin n)) (long active : Finset N) (a : ℝ) :
    (∑ C, dyadicMass (activeClusterWidth S long active a C)) ≤ ∑ i ∈ active, dyadicMass (S i).card := by
  let C := ↥(activeLongPartition S long active a)
  let e : C ↪ N := ⟨activeMinTerm S long active a, fun U V h => by
    by_contra hne
    have hdis := Finset.disjoint_left.mp (activeClusterTerms_disjoint S long active a U V hne)
    exact hdis (activeMinTerm_mem S long active a U) (h ▸ activeMinTerm_mem S long active a V)⟩
  have hs : (Finset.univ : Finset C).map e ⊆ active := by
    intro i hi
    obtain ⟨U,_,rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_inter.mp (activeMinTerm_mem S long active a U)).2
  calc
    _ = ∑ i ∈ (Finset.univ : Finset C).map e, dyadicMass (S i).card := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (dyadicMass_pos (S i).card).le)

theorem activeClusterTerms_card_le [Fintype N] (S : N → Finset (Fin n)) (long active : Finset N) (r : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (hsmall : (r:ℝ)*a*(1+a)^r < 1)
    (hwidth : ∀ i ∈ long, (S i).Nonempty)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (C : ↥(activeLongPartition S long active a)) : (activeClusterTerms S long active a C).card ≤ r :=
  (Finset.card_le_card Finset.inter_subset_left).trans
    (staticLongPartition_card_le S long r ha hsmall hwidth hread (Finset.mem_filter.mp C.property).1)

/-- Union width is linear in the minimum *active* width; this follows by
using a surviving term as the reference vertex of the static component. -/
theorem activeClusterUnion_width_le [Fintype N] (S : N → Finset (Fin n)) (long active : Finset N) (r : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (hsmall : (r:ℝ)*a*(1+a)^r < 1)
    (hwidth : ∀ i ∈ long, (S i).Nonempty)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (C : ↥(activeLongPartition S long active a)) :
    (((activeClusterTerms S long active a C).biUnion S).card : ℝ) ≤
      r*(1+a)^r*activeClusterWidth S long active a C := by
  let T := activeClusterTerms S long active a C
  let w := activeClusterWidth S long active a C
  have hC := (Finset.mem_filter.mp C.property).1
  have hCard := staticLongPartition_card_le S long r ha hsmall hwidth hread hC
  have hT : T.card ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans hCard
  have hi := (Finset.mem_inter.mp (activeMinTerm_mem S long active a C)).1
  calc
    _ ≤ ∑ i ∈ T, ((S i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, (1+a)^r*(w:ℝ) := Finset.sum_le_sum (fun i hm =>
      (staticLongPartition_width_ratio S long ha hC hi (Finset.mem_inter.mp hm).1).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hCard) (Nat.cast_nonneg _)))
    _ = (T.card:ℝ)*((1+a)^r*w) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ r by exact_mod_cast hT)
        (show 0 ≤ (1+a)^r*(w:ℝ) by positivity)
      simpa only [mul_assoc] using hh

theorem activeEnvelope_union_gain (S : N → Finset (Fin n)) (long active : Finset N)
    {a : ℝ} (ha : 0 ≤ a) (C D : ↥(activeLongPartition S long active a))
    (hne : C ≠ D) (hw : activeClusterWidth S long active a C ≤ activeClusterWidth S long active a D)
    {A B : Finset N} (hA : A ∈ (activeClusterTerms S long active a C).powerset.erase ∅)
    (hB : B ∈ (activeClusterTerms S long active a D).powerset.erase ∅) :
    (1+a/2)*(activeClusterWidth S long active a C : ℝ) ≤ ((A.biUnion S ∪ B.biUnion S).card : ℝ) := by
  have hsubA := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
  have hsubB := Finset.mem_powerset.mp (Finset.mem_erase.mp hB).2
  refine staticLongPartition_union_gain S long ha (Finset.mem_filter.mp C.property).1
    (Finset.mem_filter.mp D.property).1 (fun h => hne (Subtype.ext h))
    (hsubA.trans Finset.inter_subset_left) (hsubB.trans Finset.inter_subset_left)
    (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1)
    (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1) ?_ ?_
  · intro i hi
    exact_mod_cast activeClusterWidth_le S long active a C (hsubA hi)
  · intro i hi
    exact_mod_cast hw.trans (activeClusterWidth_le S long active a D (hsubB hi))

end
end LeanPapers.LowRankCuts
