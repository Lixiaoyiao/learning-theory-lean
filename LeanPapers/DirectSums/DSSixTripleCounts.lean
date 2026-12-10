import LeanPapers.DirectSums.DSSixTripletCircuits
import LeanPapers.DirectSums.DSSixTraceBounds

/-! The packed triple budget counts exactly the shattered coordinate triples. -/

namespace LeanPapers.DirectSums.DS

def sixTripleSet (q : Fin 20) : Finset (Fin 6) := Finset.univ.image (sixTripleCoords q)

theorem sixTripleSet_injective : Function.Injective sixTripleSet := by decide

theorem sixTripleSet_complete : ∀ S : Finset (Fin 6), S.card = 3 → ∃ q, sixTripleSet q = S := by decide

theorem sixTripleSet_card (q : Fin 20) : (sixTripleSet q).card = 3 :=
  (Finset.card_image_of_injective _ (sixTripleCoords_injective q)).trans (by simp)

private noncomputable def tripleIndex (q : Fin 20) : Fin 3 ≃ ↥(sixTripleSet q) :=
  Equiv.ofBijective (fun j => ⟨sixTripleCoords q j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (by
    constructor
    · exact fun _ _ h => sixTripleCoords_injective q (congrArg Subtype.val h)
    · intro x
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i,Subtype.ext hi⟩)

theorem sixProjectionFull_iff_shatteredTriple (W : Finset (Fin 6 → Bool)) (q : Fin 20) :
    sixProjectionFull W (sixTripleCoords q) ↔ sixTripleSet q ∈ shatteredBinaryTriples W := by
  classical
  let e := tripleIndex q
  have hE (j : Fin 3) : (e j).val = sixTripleCoords q j := rfl
  constructor
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sixTripleSet_card q⟩,?_⟩
    intro p
    obtain ⟨w,hw,hfit⟩ := h (p ∘ e)
    refine ⟨w,hw,fun i => ?_⟩
    let j := e.symm i
    have he : e j = i := e.apply_symm_apply i
    rw [← he,hE]
    exact hfit j
  · intro h p
    obtain ⟨w,hw,hfit⟩ := (Finset.mem_filter.mp h).2 (p ∘ e.symm)
    refine ⟨w,hw,fun j => ?_⟩
    have hh := hfit (e j)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,hE] using hh

theorem sixTripleSignature_bit (W : Finset (Fin 6 → Bool)) (q : Fin 20) :
    (sixTripleSignature (sixTraceMask W)).getLsbD q = true ↔ sixTripleSet q ∈ shatteredBinaryTriples W := by
  rw [sixTripleSignature,getLsbD_packBits,← sixProjectionFull_iff_shatteredTriple,
    projection_iff_masks W _ _ (sixTriplePatternMask_spec q)]
  unfold sixTriplePresent
  let a := (List.finRange 8).any (fun p => sixTraceMask W &&& sixTriplePatternMask q p == 0#64)
  have ha : a = true ↔ ∃ p, sixTraceMask W &&& sixTriplePatternMask q p = 0#64 := by
    simp only [a,List.any_eq_true,List.mem_finRange,true_and,beq_iff_eq]
  change (!a) = true ↔ _
  constructor
  · intro h p hp
    simp only [ha.mpr ⟨p,hp⟩,Bool.not_true] at h
    contradiction
  · intro h
    cases hb : a with
    | false => rfl
    | true =>
      obtain ⟨p,hp⟩ := ha.mp hb
      exact (h p hp).elim

theorem sixTripleSignature_ne_zero_of_nonempty (W : Finset (Fin 6 → Bool))
    (h : (shatteredBinaryTriples W).Nonempty) : sixTripleSignature (sixTraceMask W) ≠ 0#20 := by
  classical
  obtain ⟨T,hT⟩ := h
  have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
  obtain ⟨q,rfl⟩ := sixTripleSet_complete T hc
  have hb := (sixTripleSignature_bit W q).mpr hT
  intro he
  simp [he] at hb

theorem sixTripleSignatures_and_eq_zero {W Z : Finset (Fin 6 → Bool)}
    (h : Disjoint (shatteredBinaryTriples W) (shatteredBinaryTriples Z)) :
    sixTripleSignature (sixTraceMask W) &&& sixTripleSignature (sixTraceMask Z) = 0#20 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let q : Fin 20 := ⟨i,hi⟩
  change (_ &&& _ : BitVec 20).getLsbD q = _
  rw [BitVec.getLsbD_and,BitVec.getLsbD_zero]
  apply Bool.eq_false_of_not_eq_true
  intro he
  obtain ⟨hW,hZ⟩ := Bool.and_eq_true_iff.mp he
  exact Finset.disjoint_left.mp h ((sixTripleSignature_bit W q).mp hW) ((sixTripleSignature_bit Z q).mp hZ)

private theorem sixCountTriplesOn_toNat (v : BitVec 20) (L : List (Fin 20)) (hL : L.length ≤ 20) :
    (sixCountTriplesOn v L).toNat = (L.filter (fun i : Fin 20 => v.getLsbD i)).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ht : L.length ≤ 20 := by simp only [List.length_cons] at hL; omega
    have hf : (L.filter (fun i : Fin 20 => v.getLsbD i)).length ≤ 20 := (List.length_filter_le _ _).trans ht
    change ((BitVec.ofBool (v.getLsbD a)).setWidth 6 + sixCountTriplesOn v L).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofBool,ih ht]
    have hb : (v.getLsbD a).toNat ≤ 1 := by cases v.getLsbD a <;> decide
    rw [Nat.mod_eq_of_lt (show (v.getLsbD a).toNat + (L.filter (fun i : Fin 20 => v.getLsbD i)).length < 2^6 by omega)]
    cases he : v.getLsbD a
    · rw [List.filter_cons_of_neg (p := fun i : Fin 20 => v.getLsbD i) (by simp only [he,Bool.false_eq_true,not_false_eq_true])]
      simp
    · rw [List.filter_cons_of_pos (p := fun i : Fin 20 => v.getLsbD i) he]
      simp [Nat.add_comm]

theorem sixCountTriples_toNat (v : BitVec 20) :
    (sixCountTriples v).toNat = (Finset.univ.filter (fun q : Fin 20 => v.getLsbD q = true)).card := by
  rw [sixCountTriples,sixCountTriplesOn_toNat _ _ (by simp)]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 20).filter _),List.toFinset_filter]
  have h : (List.finRange 20).toFinset = Finset.univ := by ext j; simp
  rw [h]

theorem sixCountTriples_signature (W : Finset (Fin 6 → Bool)) :
    (sixCountTriples (sixTripleSignature (sixTraceMask W))).toNat = (shatteredBinaryTriples W).card := by
  classical
  rw [sixCountTriples_toNat]
  let T := Finset.univ.filter (fun q : Fin 20 => (sixTripleSignature (sixTraceMask W)).getLsbD q = true)
  have h : T.image sixTripleSet = shatteredBinaryTriples W := by
    ext S
    constructor
    · rintro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (sixTripleSignature_bit W q).mp (Finset.mem_filter.mp hq).2
    · intro hS
      have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      obtain ⟨q,rfl⟩ := sixTripleSet_complete S hs
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sixTripleSignature_bit W q).mpr hS⟩,rfl⟩
  rw [← h,Finset.card_image_of_injective _ sixTripleSet_injective]

theorem sixCountTriples_or_le (x y : BitVec 20) :
    (sixCountTriples (x ||| y)).toNat ≤ (sixCountTriples x).toNat + (sixCountTriples y).toNat := by
  classical
  simp only [sixCountTriples_toNat]
  rw [show (Finset.univ.filter (fun i : Fin 20 => (x ||| y).getLsbD i = true)) =
      (Finset.univ.filter (fun i : Fin 20 => x.getLsbD i = true)) ∪
        (Finset.univ.filter (fun i : Fin 20 => y.getLsbD i = true)) by
    ext i
    simp [Bool.or_eq_true]]
  exact Finset.card_union_le _ _

end LeanPapers.DirectSums.DS
