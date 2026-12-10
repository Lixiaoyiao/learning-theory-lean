import LeanPapers.DirectSums.DSSixBitSoundness

/-! Kernel-checked connections from the six-cube circuits to the
projection and activity hypotheses of the DS obstruction. -/

namespace LeanPapers.DirectSums.DS

private theorem mask_has_bit {v : BitVec 64} (hv : v ≠ 0#64) : ∃ i : Fin 64, v.getLsbD i = true := by
  by_contra! hn
  apply hv
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_zero]
  exact Bool.eq_false_of_not_eq_true (hn ⟨i,hi⟩)

private theorem mask_ne_zero_of_bit {v : BitVec 64} (i : Fin 64) (hv : v.getLsbD i = true) : v ≠ 0#64 := by
  intro he
  simp [he] at hv

/-- A full binary projection onto the named coordinates. -/
def sixProjectionFull {k : ℕ} (W : Finset (Fin 6 → Bool)) (coords : Fin k → Fin 6) : Prop :=
  ∀ p : Fin k → Bool, ∃ w ∈ W, ∀ j, w (coords j) = p j

theorem projection_iff_masks {k : ℕ} (W : Finset (Fin 6 → Bool)) (coords : Fin k → Fin 6)
    (mask : Fin (2^k) → BitVec 64)
    (hMask : ∀ (p : Fin (2^k)) (i : Fin 64), (mask p).getLsbD i = true ↔
      ∀ j : Fin k, decodeSix i (coords j) = p.val.testBit j) :
    sixProjectionFull W coords ↔ ∀ p, sixTraceMask W &&& mask p ≠ 0#64 := by
  constructor
  · intro h p
    obtain ⟨w,hw,hfit⟩ := h (fun j => p.val.testBit j)
    let i : Fin 64 := (packBits w).toFin
    have hr : decodeSix i = w := decodeSix_pack w
    have a := (sixTraceMask_bit (W := W) i).mpr (hr.symm ▸ hw)
    have b := (hMask p i).mpr (fun j => hr.symm ▸ hfit j)
    apply mask_ne_zero_of_bit i
    simp only [BitVec.getLsbD_and,a,b,Bool.true_and]
  · intro h p
    let q := (packBits p).toFin
    obtain ⟨i,hi⟩ := mask_has_bit (h q)
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (by simpa only [BitVec.getLsbD_and] using hi)
    refine ⟨decodeSix i,(sixTraceMask_bit i).mp ha,fun j => ?_⟩
    exact ((hMask q i).mp hb j).trans (getLsbD_packBits p j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem sixQuartetPatternMask_spec : ∀ (q : Fin 15) (p : Fin 16) (i : Fin 64),
    (sixQuartetPatternMask q p).getLsbD i = true ↔
      ∀ j : Fin 4, decodeSix i (sixQuartetCoords q j) = p.val.testBit j := by native_decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem sixTriplePatternMask_spec : ∀ (q : Fin 20) (p : Fin 8) (i : Fin 64),
    (sixTriplePatternMask q p).getLsbD i = true ↔
      ∀ j : Fin 3, decodeSix i (sixTripleCoords q j) = p.val.testBit j := by native_decide

theorem sixQuartetCoords_injective : ∀ q : Fin 15, Function.Injective (sixQuartetCoords q) := by decide

theorem sixTripleCoords_injective : ∀ q : Fin 20, Function.Injective (sixTripleCoords q) := by decide

theorem sixOmitsEveryQuartet_trace_iff (W : Finset (Fin 6 → Bool)) :
    sixOmitsEveryQuartet (sixTraceMask W) = true ↔ ∀ q, ¬sixProjectionFull W (sixQuartetCoords q) := by
  classical
  rw [sixOmitsEveryQuartet_eq,List.all_eq_true]
  simp only [List.mem_finRange,true_implies,List.any_eq_true,true_and,beq_iff_eq]
  apply forall_congr'
  intro q
  rw [projection_iff_masks W _ _ (sixQuartetPatternMask_spec q)]
  simp only [not_forall,not_not]
  rfl

theorem sixOmitsEveryTriple_trace_iff (W : Finset (Fin 6 → Bool)) :
    sixOmitsEveryTriple (sixTraceMask W) = true ↔ ∀ q, ¬sixProjectionFull W (sixTripleCoords q) := by
  classical
  rw [sixOmitsEveryTriple_eq,List.all_eq_true]
  simp only [List.mem_finRange,true_implies,List.any_eq_true,true_and,beq_iff_eq]
  apply forall_congr'
  intro q
  rw [projection_iff_masks W _ _ (sixTriplePatternMask_spec q)]
  simp only [not_forall,not_not]
  rfl

theorem sixQuartet_not_full_of_atMost_three (W : Finset (Fin 6 → Bool))
    (h : AtMost (↑W : Set (Fin 6 → Bool)) 1 3) (q : Fin 15) : ¬sixProjectionFull W (sixQuartetCoords q) := by
  intro hf
  have hh : HasDim (↑W : Set (Fin 6 → Bool)) 1 4 :=
    hasDim_of_binary_grid ⟨sixQuartetCoords q,sixQuartetCoords_injective q⟩ (fun _ => id)
      (fun _ => Function.injective_id) hf
  exact (by decide : ¬(4:ℕ) ≤ 3) (h 4 hh)

theorem sixTrace_exists_activity_le_three (W : Finset (Fin 6 → Bool)) (hNE : W.Nonempty)
    (hQ : ∀ q, ¬sixProjectionFull W (sixQuartetCoords q)) :
    ∃ w ∈ W, (activeDirections W w).card ≤ 3 := by
  by_contra! hd
  exact six_degree_four_impossible (sixTraceMask W) (sixTraceMask_ne_zero hNE)
    (sixTraceMask_atLeastFour W hd) ((sixOmitsEveryQuartet_trace_iff W).mpr hQ)

private theorem full_triple_in_shattering (W : Finset (Fin 6 → Bool)) (q : Fin 20)
    (hf : sixProjectionFull W (sixTripleCoords q)) : (shatteredBinaryTriples W).Nonempty := by
  classical
  let S := Finset.univ.image (sixTripleCoords q)
  have hm (j : Fin 3) : sixTripleCoords q j ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩⟩
  · unfold S
    simp only [Finset.card_image_of_injective _ (sixTripleCoords_injective q),Finset.card_univ,Fintype.card_fin]
  · intro p
    obtain ⟨w,hw,ha⟩ := hf (fun j => p ⟨sixTripleCoords q j,hm j⟩)
    refine ⟨w,hw,fun i => ?_⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp i.property
    have he : (⟨sixTripleCoords q j,hm j⟩ : ↥S) = i := Subtype.ext hj
    rw [← he]
    exact ha j

theorem sixTrace_has_shattered_triple (W : Finset (Fin 6 → Bool)) (hNE : W.Nonempty)
    (hm : ∀ w ∈ W, 3 ≤ (activeDirections W w).card)
    (hQ : ∀ q, ¬sixProjectionFull W (sixQuartetCoords q)) : (shatteredBinaryTriples W).Nonempty := by
  by_contra! h
  have hT : ∀ q, ¬sixProjectionFull W (sixTripleCoords q) := fun q hf =>
    (full_triple_in_shattering W q hf).ne_empty h
  exact six_degree_three_owns_triple (sixTraceMask W) (sixTraceMask_ne_zero hNE)
    (sixTraceMask_atLeastThree W hm) ((sixOmitsEveryQuartet_trace_iff W).mpr hQ)
    ((sixOmitsEveryTriple_trace_iff W).mpr hT)

end LeanPapers.DirectSums.DS
