import LeanPapers.LowRankCuts.DNFTruncationParameters
import LeanPapers.LowRankCuts.HeadFiberDNF

/-! The actual trimmed fiber, split into short terms and active long clusters. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]

def dnfTermMass (C : N → Conjunction (Fin n)) (U : Finset N) : ℝ :=
  ∑ i ∈ U, dyadicMass (C i).support.card

def trimmedDNFTerms (C : N → Conjunction (Fin n)) (active : Finset N) (wmax : ℕ) : Finset N :=
  active.filter (fun i => (C i).support.card ≤ wmax)

def shortDNFTerms (C : N → Conjunction (Fin n)) (active : Finset N) (W : ℕ) : Finset N :=
  active.filter (fun i => (C i).support.card < W)

def longDNFTerms (C : N → Conjunction (Fin n)) (W wmax : ℕ) : Finset N :=
  Finset.univ.filter (fun i => W ≤ (C i).support.card ∧ (C i).support.card ≤ wmax)

omit [Fintype N] [DecidableEq N] in
theorem dnfTermMass_mono (C : N → Conjunction (Fin n)) {A B : Finset N} (hAB : A ⊆ B) :
    dnfTermMass C A ≤ dnfTermMass C B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB (fun _ _ _ => (dyadicMass_pos _).le)

omit [Fintype N] [DecidableEq N] in
private theorem sum_subtype_dyadicMass (C : N → Conjunction (Fin n)) (U : Finset N) :
    (∑ i : ↥U, dyadicMass (C i.val).support.card) = dnfTermMass C U := by
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun i => dyadicMass (C i).support.card)

omit [DecidableEq N] in
private theorem subtype_read (C : N → Conjunction (Fin n)) (U : Finset N) {r : ℕ}
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r) :
    ∀ v, (Finset.univ.filter (fun i : ↥U => v ∈ (C i.val).support)).card ≤ r := by
  intro v
  refine (Finset.card_le_card_of_injOn (fun i : ↥U => i.val)
    (t := Finset.univ.filter (fun i => v ∈ (C i).support)) ?_ Subtype.val_injective.injOn).trans (hread v)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

omit [DecidableEq N] in
theorem denseDNFFiber_error {r : ℕ} (hr : 0 < r) (C : N → Conjunction (Fin n)) (U : Finset N)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hmass : dnfDenseMass r γ ≤ dnfTermMass C U) :
    l2Norm (fun x => dnfSign U (fun i => (C i).holds) x - 1) ≤ γ^5 := by
  let D (i : ↥U) := C i.val
  have hd : ∀ x, dnfSign Finset.univ (fun i : ↥U => (D i).holds) x = dnfSign U (fun i => (C i).holds) x := by
    intro x
    unfold dnfSign
    have h : (∃ i ∈ (Finset.univ : Finset ↥U), (D i).holds x) ↔ ∃ i ∈ U, (C i).holds x :=
      ⟨fun ⟨i,_,hi⟩ => ⟨i.val,i.property,hi⟩,fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,Finset.mem_univ _,hx⟩⟩
    simp only [h]
  have hr' : readOutside Finset.univ D ∅ r := by
    intro v _
    convert subtype_read C U hread v using 1
    congr 1
    ext i
    simp [D]
  have h := read_dnf_distance_to_one hr D hr'
  simp_rw [hd] at h
  change l2Norm (fun x => dnfSign U (fun i => (C i).holds) x - 1) ≤
    2*Real.exp (-(∑ i : ↥U, dyadicMass (C i.val).support.card)/(2*(r:ℝ))) at h
  rw [sum_subtype_dyadicMass] at h
  exact h.trans (dnfDenseMass_distance r hr hγ hmass)

/-- The signed DNF on the trimmed terms is the complement product of the
actual short terms and the active long-cluster ORs. -/
theorem trimmedDNFFiber_factorization (C : N → Conjunction (Fin n)) (U : Finset N) {W wmax : ℕ}
    (hwidth : ∀ i ∈ U, (C i).support.card ≤ wmax) (a : ℝ) (x : Cube (Fin n)) :
    let S := fun i => (C i).support
    let long := longDNFTerms C W wmax
    let T := activeClusterTerms S long U a
    dnfSign U (fun i => (C i).holds) x =
      1-2*((∏ i : ↥(shortDNFTerms C U W), (1-indicator (C i.val).holds x)) *
        ∏ j, (1-clusterOr C (T j) x)) := by
  let S := fun i => (C i).support
  let long := longDNFTerms C W wmax
  let T := activeClusterTerms S long U a
  let A := ↥(shortDNFTerms C U W)
  let B := ↥(activeLongPartition S long U a)
  change dnfSign U (fun i => (C i).holds) x =
    1-2*((∏ i : A, (1-indicator (C i.val).holds x)) * ∏ j : B, (1-clusterOr C (T j) x))
  by_cases h : ∃ i ∈ U, (C i).holds x
  · rw [dnfSign, if_pos h]
    obtain ⟨i,hi,hx⟩ := h
    by_cases hs : (C i).support.card < W
    · let j : A := ⟨i,Finset.mem_filter.mpr ⟨hi,hs⟩⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [indicator, if_pos hx, sub_self])]
      ring
    · have hlong : i ∈ long :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hs,hwidth i hi⟩
      have hcover := activeLongPartition_cover S long U a
      have hu : i ∈ Finset.univ.biUnion T := by rw [hcover]; exact Finset.mem_inter.mpr ⟨hlong,hi⟩
      obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hu
      have hz : 1-clusterOr C (T j) x = 0 := by
        rw [clusterOr, indicator, if_pos ⟨i,hij,hx⟩, sub_self]
      rw [Finset.prod_eq_zero hj hz]
      ring
  · rw [dnfSign, if_neg h]
    have hA : (∏ i : A, (1-indicator (C i.val).holds x)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      rw [indicator, if_neg (fun hx => h ⟨i.val,(Finset.mem_filter.mp i.property).1,hx⟩),sub_zero]
    have hB : (∏ j : B, (1-clusterOr C (T j) x)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      rw [clusterOr, indicator, if_neg, sub_zero]
      rintro ⟨i,hi,hx⟩
      exact h ⟨i,(Finset.mem_inter.mp hi).2,hx⟩
    rw [hA,hB]
    norm_num

/-- One global pair of degree choices gives the B.5 error for the concrete
active-cluster polynomial on any sparse trimmed fiber. -/
theorem sparseDNFFiber_unmasked_error {r : ℕ} (hr : 0 < r) (C : N → Conjunction (Fin n))
    (U : Finset N) {W wmax : ℕ} (hW : r+1 ≤ W)
    (hwidth : ∀ i ∈ U, (C i).support.card ≤ wmax)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hΛ : dnfTermMass C U ≤ dnfDenseMass r γ) :
    let T := activeClusterTerms (fun i => (C i).support) (longDNFTerms C W wmax) U (dnfCloseThreshold r)
    let a₀ := nativeClusterScale C T
    let short := fun i : ↥(shortDNFTerms C U W) => C i.val
    let c := fiberClusterApproximant (dnfLongDegree r γ) a₀ (shortConjunctionPolynomial short (dnfShortDegree r γ))
        (fun i => walshCoeff (centeredCluster C (T i)))
    l2Norm (fun x => c x - dnfSign U (fun i => (C i).holds) x) ≤ 6*γ^5 := by
  let S := fun i => (C i).support
  let long := longDNFTerms C W wmax
  let a := dnfCloseThreshold r
  let T := activeClusterTerms S long U a
  let short := fun i : ↥(shortDNFTerms C U W) => C i.val
  have hM (i : N) (hi : i ∈ long) : W ≤ (S i).card ∧ (S i).card ≤ wmax := (Finset.mem_filter.mp hi).2
  have hsub (i : ↥(activeLongPartition S long U a)) : T i ⊆ U := Finset.inter_subset_right
  have hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j) := activeClusterTerms_disjoint S long U a
  have hrep (v : Fin n) : ((Finset.univ.biUnion T).filter (fun t => v ∈ (C t).support)).card ≤ r :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hread v)
  have hrd (v : Fin n) : (Finset.univ.filter (fun i => v ∈ clusterUnion C (T i))).card ≤ r :=
    (clusterUnion_read_le C T hdis v).trans (hrep v)
  have hmassLong : (∑ i, average (clusterOr C (T i))) ≤ dnfDenseMass r γ :=
    (cluster_activation_mass_le C T hdis U hsub).trans hΛ
  have hprob (i : ↥(activeLongPartition S long U a)) : average (clusterOr C (T i)) ≤ 1/2 :=
    activeCluster_probability_le_half C long U r W hW (fun j hj => (hM j hj).1) hread i
  have hshort : (∑ i, dyadicMass (short i).support.card) ≤ dnfDenseMass r γ := by
    have h := sum_subtype_dyadicMass C (shortDNFTerms C U W)
    change (∑ i : ↥(shortDNFTerms C U W), dyadicMass (C i.val).support.card) ≤ _
    rw [h]
    exact (dnfTermMass_mono C (Finset.filter_subset _ _)).trans hΛ
  have hf := dnfShortDegree_fourth hr short (subtype_read C _ hread) hγ hshort
  have hl := dnfLongDegree_fourth hr C T hrd hprob hγ hmassLong
  have h := nativeUnmaskedApproximation_l2 hγ.le hγ₁ short C T hprob
    (dnfShortDegree r γ) (dnfLongDegree r γ) hf hl
  dsimp only at h ⊢
  have he (x : Cube (Fin n)) :
      1 - 2 * ((∏ i, (1-indicator (short i).holds x)) * ∏ j, (1-clusterOr C (T j) x)) =
        dnfSign U (fun i => (C i).holds) x := (trimmedDNFFiber_factorization C U hwidth a x).symm
  simp only [he] at h
  exact h

end
end LeanPapers.LowRankCuts
