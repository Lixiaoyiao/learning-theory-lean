import LeanPapers.DirectSums.DSSixBoundaryMasks
import LeanPapers.DirectSums.DSSixRelabel

/-! A degree-two tag vertex requires seven distinct shattered triples. -/

namespace LeanPapers.DirectSums.DS

def sixNoFullQuartet (W : Finset (Fin 6 → Bool)) : Prop :=
  ∀ e : Fin 4 ↪ Fin 6, ¬sixProjectionFull W e

theorem sixNoFullQuartet.mono {W Z : Finset (Fin 6 → Bool)} (h : sixNoFullQuartet Z) (hle : W ⊆ Z) :
    sixNoFullQuartet W := by
  intro e he
  apply h e
  intro p
  obtain ⟨w,hw,hf⟩ := he p
  exact ⟨w,hle hw,hf⟩

theorem sixNoFullQuartet.relabel {W : Finset (Fin 6 → Bool)} (h : sixNoFullQuartet W)
    (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) : sixNoFullQuartet (sixRelabelTrace e a W) := by
  intro coords hf
  let c : Fin 4 ↪ Fin 6 := coords.trans e.symm.toEmbedding
  apply h c
  apply (sixProjectionFull_relabel W e a c).mp
  simpa only [c, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.comp_def, Equiv.apply_symm_apply] using hf

theorem sixNoFullQuartet.omits {W : Finset (Fin 6 → Bool)} (h : sixNoFullQuartet W) :
    sixOmitsEveryQuartet (sixTraceMask W) = true :=
  (sixOmitsEveryQuartet_trace_iff W).mpr (fun q => h ⟨_,sixQuartetCoords_injective q⟩)

theorem sixRelabel_min_three (W : Finset (Fin 6 → Bool)) (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool)
    (h : ∀ w ∈ W, 3 ≤ (activeDirections W w).card) :
    ∀ b ∈ sixRelabelTrace e a W, 3 ≤ (activeDirections (sixRelabelTrace e a W) b).card := by
  intro b hb
  obtain ⟨w,rfl⟩ := (sixRelabel e a).surjective b
  have hw := (sixRelabel_mem_trace_iff e a W w).mp hb
  rw [sixRelabel_activity_card e a hw]
  exact h w hw

private theorem sixSwap_zero_bit (j : Fin 6) (v : BitVec 64) :
    (sixSwap j v).getLsbD 0 = v.getLsbD (2^j.val) := by
  exact (sixSwap_bit j v (0 : Fin 64)).trans (by fin_cases j <;> rfl)

private theorem sixMask_exact_standard_center (v : BitVec 64) (hZero : v.getLsbD 0 = true)
    (h : ∀ j : Fin 6, (sixSwap j v).getLsbD 0 = true ↔ j < 3) :
    v &&& 0x0000000100010117#64 = 0x0000000000000017#64 := by
  have hi (j : Fin 6) : v.getLsbD (2^j.val) = decide (j < 3) := by
    by_cases hj : j < 3
    · have he : decide (j < 3) = true := decide_eq_true_eq.mpr hj
      rw [he,← sixSwap_zero_bit]
      exact (h j).mpr hj
    · have he : decide (j < 3) = false := by simp [hj]
      rw [he,← sixSwap_zero_bit]
      exact Bool.eq_false_of_not_eq_true (fun hh => hj ((h j).mp hh))
  have h₁ : v.getLsbD 1 = true := hi 0
  have h₂ : v.getLsbD 2 = true := hi 1
  have h₄ : v.getLsbD 4 = true := hi 2
  have h₈ : v.getLsbD 8 = false := hi 3
  have h₁₆ : v.getLsbD 16 = false := hi 4
  have h₃₂ : v.getLsbD 32 = false := hi 5
  bv_decide

private theorem sixOmitTriples_of_empty (W : Finset (Fin 6 → Bool)) (h : shatteredBinaryTriples W = ∅) :
    sixOmitsEveryTriple (sixTraceMask W) = true := by
  apply (sixOmitsEveryTriple_trace_iff W).mpr
  intro q hq
  have hh := (sixProjectionFull_iff_shatteredTriple W q).mp hq
  simp [h] at hh

theorem sixBoundary_owns_triple_of_budget_two (W : Finset (Fin 6 → Bool)) (hNE : W.Nonempty)
    (hMin : ∀ w ∈ W, 3 ≤ (activeDirections W w).card) (hQ : sixNoFullQuartet W)
    (hT : (shatteredBinaryTriples W).card ≤ 2) : (shatteredBinaryTriples (sixBoundary W)).Nonempty := by
  by_contra! hNone
  obtain ⟨w,hw,hcard⟩ := sixTrace_exists_activity_le_three W hNE (fun q => hQ ⟨_,sixQuartetCoords_injective q⟩)
  have ht := Nat.le_antisymm hcard (hMin w hw)
  obtain ⟨e,hz,hdirs⟩ := sixTraceMask_normalized_degree_three hw ht
  let U := sixRelabelTrace e w W
  let v := sixTraceMask U
  let b := sixTraceMask (sixBoundary U)
  have hm : ∀ a ∈ U, 3 ≤ (activeDirections U a).card := sixRelabel_min_three W e w hMin
  have hC : sixCountTriples (sixTripleSignature v) ≤ 2#6 := by
    change (sixCountTriples (sixTripleSignature v)).toNat ≤ 2
    rw [sixCountTriples_signature,sixRelabel_shatteredBinaryTriples_card]
    exact hT
  have hEmpty : shatteredBinaryTriples (sixBoundary U) = ∅ := by
    change shatteredBinaryTriples (sixTightBoundary (sixRelabelTrace e w W)) = ∅
    rw [sixRelabel_tightBoundary,sixRelabel_shatteredBinaryTriples]
    change shatteredBinaryTriples (sixTightBoundary W) = ∅ at hNone
    simp [hNone]
  exact six_small_budget_boundary_owns_triple v b (sixTraceMask_atLeastThree _ hm) (hQ.relabel e w).omits
    (sixMask_exact_standard_center v hz hdirs) hC (sixTraceMask_boundary _ hm) (sixOmitTriples_of_empty _ hEmpty)

theorem sixRelabelTrace_union (e : Equiv.Perm (Fin 6)) (a : Fin 6 → Bool) (W Z : Finset (Fin 6 → Bool)) :
    sixRelabelTrace e a W ∪ sixRelabelTrace e a Z = sixRelabelTrace e a (W ∪ Z) := by
  classical
  unfold sixRelabelTrace
  rw [Finset.map_union]

theorem six_degree_two_vertex_budget (W Z : Finset (Fin 6 → Bool))
    (hW : W.Nonempty) (hZ : Z.Nonempty)
    (hmW : ∀ w ∈ W, 3 ≤ (activeDirections W w).card) (hmZ : ∀ w ∈ Z, 3 ≤ (activeDirections Z w).card)
    (hQ : sixNoFullQuartet (W ∪ Z))
    (hWZ : sixBoundary W ⊆ Z) (hZW : sixBoundary Z ⊆ W)
    (hd : Disjoint (shatteredBinaryTriples W) (shatteredBinaryTriples Z)) :
    7 ≤ (shatteredBinaryTriples W).card + (shatteredBinaryTriples Z).card := by
  classical
  have hWF := hQ.mono (Finset.subset_union_left : W ⊆ W ∪ Z)
  have hZF := hQ.mono (Finset.subset_union_right : Z ⊆ W ∪ Z)
  have hB (T T' : Finset (Fin 6 → Bool)) (hN : T.Nonempty)
      (hm : ∀ w ∈ T, 3 ≤ (activeDirections T w).card) (hq : sixNoFullQuartet T)
      (hsub : sixBoundary T ⊆ T') (hTr : Disjoint (shatteredBinaryTriples T) (shatteredBinaryTriples T')) :
      3 ≤ (shatteredBinaryTriples T).card := by
    by_contra! hc
    obtain ⟨j,hj⟩ := sixBoundary_owns_triple_of_budget_two T hN hm hq (by omega)
    have hT : sixBoundary T ⊆ T := fun _ hh => (mem_sixBoundary.mp hh).1
    exact Finset.disjoint_left.mp hTr (shatteredBinaryTriples_mono hT hj) (shatteredBinaryTriples_mono hsub hj)
  have hW₀ := hB W Z hW hmW hWF hWZ hd
  have hZ₀ := hB Z W hZ hmZ hZF hZW hd.symm
  by_contra! hsum
  have hW₃ : (shatteredBinaryTriples W).card = 3 := by omega
  have hZ₃ : (shatteredBinaryTriples Z).card = 3 := by omega
  obtain ⟨w,hw,hc⟩ := sixTrace_exists_activity_le_three W hW (fun q => hWF ⟨_,sixQuartetCoords_injective q⟩)
  obtain ⟨e,h0,hdirs⟩ := sixTraceMask_normalized_degree_three hw (Nat.le_antisymm hc (hmW w hw))
  let U := sixRelabelTrace e w W
  let T := sixRelabelTrace e w Z
  let u := sixTraceMask U
  let t := sixTraceMask T
  have hu : ∀ x ∈ U, 3 ≤ (activeDirections U x).card := sixRelabel_min_three W e w hmW
  have ht : ∀ x ∈ T, 3 ≤ (activeDirections T x).card := sixRelabel_min_three Z e w hmZ
  have hbU : sixBoundary U ⊆ T := (sixRelabel_boundary_coverage_iff W Z e w).mpr hWZ
  have hbT : sixBoundary T ⊆ U := (sixRelabel_boundary_coverage_iff Z W e w).mpr hZW
  have hQU : sixOmitsEveryQuartet (u ||| t) = true := by
    rw [show u ||| t = sixTraceMask (U ∪ T) from (sixTraceMask_union _ _).symm]
    unfold U T
    rw [sixRelabelTrace_union]
    exact (hQ.relabel e w).omits
  have hcU : sixCountTriples (sixTripleSignature u) = 3#6 := by
    apply BitVec.eq_of_toNat_eq
    change (sixCountTriples (sixTripleSignature (sixTraceMask U))).toNat = 3
    rw [sixCountTriples_signature,sixRelabel_shatteredBinaryTriples_card,hW₃]
  have hcT : sixCountTriples (sixTripleSignature t) = 3#6 := by
    apply BitVec.eq_of_toNat_eq
    change (sixCountTriples (sixTripleSignature (sixTraceMask T))).toNat = 3
    rw [sixCountTriples_signature,sixRelabel_shatteredBinaryTriples_card,hZ₃]
  have hdis : sixTripleSignature u &&& sixTripleSignature t = 0#20 :=
    sixTripleSignatures_and_eq_zero ((sixRelabel_shatteredBinaryTriples_disjoint_iff W Z e w).mpr hd)
  apply six_degree_two_budget_three_three u t (sixMask_exact_standard_center u h0 hdirs)
    (sixTraceMask_atLeastThree _ hu) (sixTraceMask_atLeastThree _ ht) ?_ ?_ hdis hQU hcU hcT
  · rw [← sixTraceMask_boundary U hu]
    exact sixTraceMask_and_of_subset hbU
  · rw [← sixTraceMask_boundary T ht]
    exact sixTraceMask_and_of_subset hbT

end LeanPapers.DirectSums.DS
