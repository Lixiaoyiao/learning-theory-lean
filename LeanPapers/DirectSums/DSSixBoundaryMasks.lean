import LeanPapers.DirectSums.DSSixTripleCounts
import LeanPapers.DirectSums.DSSixRelabel

/-! Boolean selection of the degree-three boundary, unions and containment. -/

namespace LeanPapers.DirectSums.DS

noncomputable abbrev sixBoundary (W : Finset (Fin 6 → Bool)) : Finset (Fin 6 → Bool) := sixTightBoundary W

theorem mem_sixBoundary {W : Finset (Fin 6 → Bool)} {w : Fin 6 → Bool} :
    w ∈ sixBoundary W ↔ w ∈ W ∧ (activeDirections W w).card = 3 := Finset.mem_filter

private theorem bit_true_ext (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

theorem sixTraceMask_union (W Z : Finset (Fin 6 → Bool)) :
    sixTraceMask (W ∪ Z) = sixTraceMask W ||| sixTraceMask Z := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 64 := ⟨j,hj⟩
  apply bit_true_ext
  change (sixTraceMask (W ∪ Z)).getLsbD i = true ↔ (_ ||| _ : BitVec 64).getLsbD i = true
  simp only [BitVec.getLsbD_or,Bool.or_eq_true,sixTraceMask_bit,Finset.mem_union]

theorem sixTraceMask_and_of_subset {W Z : Finset (Fin 6 → Bool)} (h : W ⊆ Z) :
    sixTraceMask W &&& sixTraceMask Z = sixTraceMask W := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 64 := ⟨j,hj⟩
  apply bit_true_ext
  change (_ &&& _ : BitVec 64).getLsbD i = true ↔ (sixTraceMask W).getLsbD i = true
  simp only [BitVec.getLsbD_and,Bool.and_eq_true,sixTraceMask_bit]
  exact ⟨And.left,fun ha => ⟨ha,h ha⟩⟩

theorem sixTraceMask_boundary (W : Finset (Fin 6 → Bool)) (h : ∀ w ∈ W, 3 ≤ (activeDirections W w).card) :
    sixTraceMask (sixBoundary W) = sixTraceMask W &&& ~~~sixAtLeastFour (sixTraceMask W) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 64 := ⟨j,hj⟩
  apply bit_true_ext
  change (sixTraceMask (sixBoundary W)).getLsbD i = true ↔ (_ &&& _ : BitVec 64).getLsbD i = true
  simp only [BitVec.getLsbD_and,Bool.and_eq_true,sixTraceMask_bit,mem_sixBoundary]
  by_cases hw : decodeSix i ∈ W
  · have ha := h _ hw
    have hb := sixAtLeastFour_trace_bit W i hw
    rw [BitVec.getLsbD_not]
    simp only [i.isLt,decide_true,Bool.true_and,hw]
    cases hc : (sixAtLeastFour (sixTraceMask W)).getLsbD i with
    | false =>
      have hh : ¬4 ≤ (activeDirections W (decodeSix i)).card := fun hd =>
        Bool.false_ne_true (hc.symm.trans (hb.mpr hd))
      have he : (activeDirections W (decodeSix i)).card = 3 := by omega
      simp [he]
    | true =>
      have hh := hb.mp hc
      have he : (activeDirections W (decodeSix i)).card ≠ 3 := by omega
      simp [he]
  · simp [hw]

theorem shatteredBinaryTriples_mono {W Z : Finset (Fin 6 → Bool)} (h : W ⊆ Z) :
    shatteredBinaryTriples W ⊆ shatteredBinaryTriples Z := by
  classical
  intro t ht
  obtain ⟨hc,hp⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hc,fun p => (hp p).imp (fun w hw => ⟨h hw.1,hw.2⟩)⟩

end LeanPapers.DirectSums.DS
