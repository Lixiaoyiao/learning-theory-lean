import LeanPapers.DirectSums.DSSixDegreeTwoBudget
import LeanPapers.DirectSums.DSSixFaceCircuit

/-! The full three-faces covering slices with at most two shattered triples. -/

namespace LeanPapers.DirectSums.DS

noncomputable def sixFace (S : Finset (Fin 6)) (anchor : Fin 6 → Bool) :
    Finset (Fin 6 → Bool) := by
  classical
  exact Finset.univ.filter (fun w => ∀ i ∉ S, w i = anchor i)

theorem mem_sixFace {S : Finset (Fin 6)} {a w : Fin 6 → Bool} :
    w ∈ sixFace S a ↔ ∀ i ∉ S, w i = a i := by
  classical
  simp [sixFace]

theorem sixFace_anchor_mem (S : Finset (Fin 6)) (a : Fin 6 → Bool) : a ∈ sixFace S a :=
  mem_sixFace.mpr (fun _ _ => rfl)

theorem sixFace_congr {S : Finset (Fin 6)} {a b : Fin 6 → Bool}
    (h : ∀ i ∉ S, a i = b i) : sixFace S a = sixFace S b := by
  ext w
  simp only [mem_sixFace]
  exact ⟨fun ha i hi => (ha i hi).trans (h i hi), fun hb i hi => (hb i hi).trans (h i hi).symm⟩

theorem sixFace_shatters {W : Finset (Fin 6 → Bool)} {S : Finset (Fin 6)} {a : Fin 6 → Bool}
    (hS : S.card = 3) (h : sixFace S a ⊆ W) : S ∈ shatteredBinaryTriples W := by
  apply (mem_shatteredBinaryTriples_iff _ _).mpr
  refine ⟨hS, fun p => ?_⟩
  let w (i : Fin 6) := if hi : i ∈ S then p ⟨i,hi⟩ else a i
  exact ⟨w, h (mem_sixFace.mpr (fun i hi => dif_neg hi)), fun i => dif_pos i.property⟩

theorem shatteredBinaryTriples_sixFace {S : Finset (Fin 6)} (hS : S.card = 3) (a : Fin 6 → Bool) :
    shatteredBinaryTriples (sixFace S a) = {S} := by
  ext T
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hT, hp⟩ := (mem_shatteredBinaryTriples_iff _ _).mp h
    have hTS : T ⊆ S := by
      intro i hi
      by_contra hni
      obtain ⟨w,hw,hfit⟩ := hp (fun j => !(a j.val))
      have he : a i = !(a i) := (mem_sixFace.mp hw i hni).symm.trans (hfit ⟨i,hi⟩)
      cases ha : a i <;> simp [ha] at he
    exact Finset.eq_of_subset_of_card_le hTS (hS.trans hT.symm).le
  · rintro rfl
    exact sixFace_shatters hS Finset.Subset.rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3300000 in
theorem sixZeroFaceMask_bit : ∀ (q : Fin 20) (i : Fin 64),
    (sixZeroFaceMask q).getLsbD i = true ↔ ∀ j ∉ sixTripleSet q, decodeSix i j = false := by
  decide

theorem sixTraceMask_zeroFace (q : Fin 20) :
    sixTraceMask (sixFace (sixTripleSet q) (fun _ => false)) = sixZeroFaceMask q := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 64 := ⟨j,hj⟩
  change (sixTraceMask _).getLsbD i = (sixZeroFaceMask _).getLsbD i
  rw [Bool.eq_iff_iff,sixTraceMask_bit,sixZeroFaceMask_bit,mem_sixFace]

theorem sixTraceMask_and_eq_iff_subset {W Z : Finset (Fin 6 → Bool)} :
    sixTraceMask W &&& sixTraceMask Z = sixTraceMask W ↔ W ⊆ Z := by
  refine ⟨fun he w hw => ?_, sixTraceMask_and_of_subset⟩
  let i : Fin 64 := (packBits w).toFin
  have h := congrArg (fun v : BitVec 64 => v.getLsbD i) he
  change (sixTraceMask W &&& sixTraceMask Z).getLsbD i = (sixTraceMask W).getLsbD i at h
  rw [BitVec.getLsbD_and,(sixTraceMask_bit i).mpr (decodeSix_pack w ▸ hw),Bool.true_and] at h
  simpa only [i,decodeSix_pack] using (sixTraceMask_bit i).mp h

theorem sixFace_subset_for_row {W : Finset (Fin 6 → Bool)} {w : Fin 6 → Bool} (hw : w ∈ W)
    (hMin : ∀ u ∈ W, 3 ≤ (activeDirections W u).card) (hQ : sixNoFullQuartet W)
    (hT : (shatteredBinaryTriples W).card ≤ 2) : ∃ S : Finset (Fin 6),
    S.card = 3 ∧ sixFace S w ⊆ W := by
  classical
  let e : Equiv.Perm (Fin 6) := Equiv.refl _
  let Z := sixRelabelTrace e w W
  have hz : (fun _ : Fin 6 => false) ∈ Z := by
    simpa only [Z,sixRelabel_self] using (sixRelabel_mem_trace_iff e w W w).mpr hw
  have hd : decodeSix 0 = fun _ => false := by funext i; simp [decodeSix]
  have hb := (sixTraceMask_bit (W := Z) 0).mpr (hd.symm ▸ hz)
  have hTZ : sixCountTriples (sixTripleSignature (sixTraceMask Z)) ≤ 2#6 := by
    change (sixCountTriples (sixTripleSignature (sixTraceMask Z))).toNat ≤ 2
    rw [sixCountTriples_signature, sixRelabel_shatteredBinaryTriples_card]
    exact hT
  have hSome : ∃ q, sixFace (sixTripleSet q) (fun _ => false) ⊆ Z := by
    by_contra! hNone
    apply six_degree_three_small_budget_contains_zero_face (sixTraceMask Z) hb
      (sixTraceMask_atLeastThree Z (sixRelabel_min_three W e w hMin)) (hQ.relabel e w).omits hTZ
    rw [sixOmitsEveryZeroFace_eq,List.all_eq_true]
    intro q _
    rw [bne_iff_ne, ← sixTraceMask_zeroFace, BitVec.and_comm (sixTraceMask Z)]
    exact fun he => hNone q (sixTraceMask_and_eq_iff_subset.mp he)
  obtain ⟨q,hq⟩ := hSome
  refine ⟨sixTripleSet q,sixTripleSet_card q, fun u hu => (sixRelabel_mem_trace_iff e w W u).mp ?_⟩
  apply hq
  apply mem_sixFace.mpr
  intro i hi
  change (u i ^^ w i) = false
  rw [mem_sixFace.mp hu i hi, Bool.xor_self]

theorem sixFace_eq_of_subset {W : Finset (Fin 6 → Bool)} {S : Finset (Fin 6)} {a b : Fin 6 → Bool}
    (hS : S.card = 3) (hQ : sixNoFullQuartet W) (ha : sixFace S a ⊆ W) (hb : sixFace S b ⊆ W) :
    sixFace S a = sixFace S b := by
  classical
  apply sixFace_congr
  intro j hj
  by_contra hn
  let T := insert j S
  have hT : T.card = 4 := by simp [T, Finset.card_insert_of_notMem hj, hS]
  let e : Fin 4 ≃ ↥T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hT)).symm
  let coords : Fin 4 ↪ Fin 6 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let jj : ↥T := ⟨j, Finset.mem_insert_self _ _⟩
  apply hQ coords
  intro p
  have hp : p (e.symm jj) = a j ∨ p (e.symm jj) = b j := by
    cases haa : a j <;> cases hbb : b j <;> cases hpp : p (e.symm jj) <;> simp_all
  have finish (c : Fin 6 → Bool) (hc : sixFace S c ⊆ W) (hm : p (e.symm jj) = c j) :
      ∃ w ∈ W, ∀ i, w (coords i) = p i := by
    let w (i : Fin 6) := if hi : i ∈ T then p (e.symm ⟨i,hi⟩) else c i
    refine ⟨w,hc (mem_sixFace.mpr ?_),fun i => ?_⟩
    · intro i hi
      by_cases hij : i = j
      · subst i
        exact (dif_pos jj.property).trans hm
      · exact dif_neg (by simpa [T,hij] using hi)
    · change w (e i).val = p i
      dsimp only [w]
      rw [dif_pos (e i).property, e.symm_apply_apply]
  exact hp.elim (finish a ha) (finish b hb)

theorem sixTrace_one_triple_is_face (W : Finset (Fin 6 → Bool)) (hNE : W.Nonempty)
    (hMin : ∀ w ∈ W, 3 ≤ (activeDirections W w).card) (hQ : sixNoFullQuartet W)
    (hT : (shatteredBinaryTriples W).card = 1) :
    ∃ (S : Finset (Fin 6)) (w : Fin 6 → Bool), S.card = 3 ∧ W = sixFace S w := by
  classical
  obtain ⟨a,ha⟩ := hNE
  obtain ⟨S,hS,hface⟩ := sixFace_subset_for_row ha hMin hQ (by omega)
  have htrip : shatteredBinaryTriples W = {S} := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (sixFace_shatters hS hface)) (by simp [hT]) |>.symm
  refine ⟨S,a,hS,Finset.Subset.antisymm ?_ hface⟩
  intro b hb
  obtain ⟨T,hTc,htface⟩ := sixFace_subset_for_row hb hMin hQ (by omega)
  have hTS : T = S := by simpa only [htrip,Finset.mem_singleton] using sixFace_shatters hTc htface
  subst T
  rw [sixFace_eq_of_subset hS hQ hface htface]
  exact sixFace_anchor_mem S b

theorem sixTrace_two_triples_extend_face (W : Finset (Fin 6 → Bool))
    (hMin : ∀ w ∈ W, 3 ≤ (activeDirections W w).card) (hQ : sixNoFullQuartet W)
    (hT : (shatteredBinaryTriples W).card = 2) {S : Finset (Fin 6)} {a : Fin 6 → Bool}
    (hS : S.card = 3) (hface : sixFace S a ⊆ W) :
    ∃ (T : Finset (Fin 6)) (b : Fin 6 → Bool),
      T.card = 3 ∧ S ≠ T ∧ W = sixFace S a ∪ sixFace T b := by
  classical
  have hn : ¬ W ⊆ sixFace S a := by
    intro h
    have he := Finset.Subset.antisymm h hface
    rw [he,shatteredBinaryTriples_sixFace hS,Finset.card_singleton] at hT
    omega
  obtain ⟨b,hb,hnb⟩ := Finset.not_subset.mp hn
  obtain ⟨T,hTc,htface⟩ := sixFace_subset_for_row hb hMin hQ hT.le
  have hST : S ≠ T := by
    rintro rfl
    exact hnb (sixFace_eq_of_subset hS hQ hface htface ▸ sixFace_anchor_mem S b)
  have htrip : shatteredBinaryTriples W = {S,T} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨sixFace_shatters hS hface,
      Finset.singleton_subset_iff.mpr (sixFace_shatters hTc htface)⟩) (by simp [hST,hT])).symm
  refine ⟨T,b,hTc,hST,Finset.Subset.antisymm ?_ (Finset.union_subset hface htface)⟩
  intro v hv
  obtain ⟨U,hU,hu⟩ := sixFace_subset_for_row hv hMin hQ hT.le
  have he : U = S ∨ U = T := by
    simpa only [htrip, Finset.mem_insert, Finset.mem_singleton] using sixFace_shatters hU hu
  rcases he with he | he
  · subst U
    exact Finset.mem_union_left _ (sixFace_eq_of_subset hS hQ hface hu ▸ sixFace_anchor_mem S v)
  · subst U
    exact Finset.mem_union_right _ (sixFace_eq_of_subset hTc hQ htface hu ▸ sixFace_anchor_mem T v)

theorem sixTrace_two_triples_is_two_faces (W : Finset (Fin 6 → Bool)) (hNE : W.Nonempty)
    (hMin : ∀ w ∈ W, 3 ≤ (activeDirections W w).card) (hQ : sixNoFullQuartet W)
    (hT : (shatteredBinaryTriples W).card = 2) :
    ∃ (S T : Finset (Fin 6)) (a b : Fin 6 → Bool),
      S.card = 3 ∧ T.card = 3 ∧ S ≠ T ∧ W = sixFace S a ∪ sixFace T b := by
  obtain ⟨a,ha⟩ := hNE
  obtain ⟨S,hS,hface⟩ := sixFace_subset_for_row ha hMin hQ hT.le
  obtain ⟨T,b,hTc,hST,he⟩ := sixTrace_two_triples_extend_face W hMin hQ hT hS hface
  exact ⟨S,T,a,b,hS,hTc,hST,he⟩

theorem sixRelabelTrace_face (e : Equiv.Perm (Fin 6)) (base : Fin 6 → Bool)
    (S : Finset (Fin 6)) (anchor : Fin 6 → Bool) :
    sixRelabelTrace e base (sixFace S anchor) =
      sixFace (S.map e.toEmbedding) (sixRelabel e base anchor) := by
  ext u
  obtain ⟨w,rfl⟩ := (sixRelabel e base).surjective u
  rw [sixRelabel_mem_trace_iff,mem_sixFace,mem_sixFace]
  constructor
  · intro h j hj
    have hn : e.symm j ∉ S := by
      intro hm
      exact hj (Finset.mem_map.mpr ⟨e.symm j,hm,e.apply_symm_apply j⟩)
    change (w (e.symm j) ^^ base (e.symm j)) = (anchor (e.symm j) ^^ base (e.symm j))
    rw [h _ hn]
  · intro h i hi
    have hn : e i ∉ S.map e.toEmbedding := by
      simpa only [Finset.mem_map_equiv,Equiv.symm_apply_apply] using hi
    have he := h (e i) hn
    change (w (e.symm (e i)) ^^ base (e.symm (e i))) = (anchor (e.symm (e i)) ^^ base (e.symm (e i))) at he
    simpa only [Equiv.symm_apply_apply,Bool.xor_left_inj] using he

def sixFreeCode (S : Finset (Fin 6)) : BitVec 6 :=
  packBits (fun i => decide (i ∈ S))

def sixFixedCode (S : Finset (Fin 6)) (a : Fin 6 → Bool) : BitVec 6 :=
  packBits (fun i => if i ∈ S then false else a i)

theorem sixFreeCode_injective : Function.Injective sixFreeCode := by
  intro S T h
  ext i
  have he := congrArg (fun x : BitVec 6 => x.getLsbD i) h
  simp only [sixFreeCode,getLsbD_packBits] at he
  simpa only [decide_eq_true_eq] using Iff.of_eq (congrArg (· = true) he)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem certificate_fullFace_bit (free fixed : BitVec 6) (i : Fin 64) :
    (SixFaceCertificate.fullFace free fixed).getLsbD i =
      ((BitVec.ofFin (w := 6) i &&& ~~~free) == fixed) := by
  fin_cases i <;> simp [SixFaceCertificate.fullFace]

theorem sixTraceMask_face (S : Finset (Fin 6)) (a : Fin 6 → Bool) :
    sixTraceMask (sixFace S a) = SixFaceCertificate.fullFace (sixFreeCode S) (sixFixedCode S a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 64 := ⟨j,hj⟩
  change (sixTraceMask _).getLsbD i = (SixFaceCertificate.fullFace _ _).getLsbD i
  rw [Bool.eq_iff_iff,sixTraceMask_bit,mem_sixFace,certificate_fullFace_bit,beq_iff_eq]
  have bit_eq (k : Fin 6) :
      (BitVec.ofFin (w := 6) i &&& ~~~sixFreeCode S).getLsbD k =
          (sixFixedCode S a).getLsbD k ↔ (k ∉ S → decodeSix i k = a k) := by
    simp only [sixFixedCode,sixFreeCode,BitVec.getLsbD_and,BitVec.getLsbD_not,getLsbD_packBits,
      k.isLt,decide_true,Bool.true_and,BitVec.getLsbD_ofFin]
    by_cases h : k ∈ S <;> simp [h,decodeSix]
  refine ⟨fun h => BitVec.eq_of_getLsbD_eq (fun k hk => (bit_eq ⟨k,hk⟩).mpr (h ⟨k,hk⟩)), ?_⟩
  exact fun he k => (bit_eq k).mp (congrArg (fun x : BitVec 6 => x.getLsbD k) he)

private theorem certificate_validFree_axes : ∀ q : Fin 20,
    (SixFaceCertificate.faceParams (sixFreeCode (sixTripleSet q)) 0#6) = true := by
  decide

theorem sixCertificate_faceParams (S : Finset (Fin 6)) (a : Fin 6 → Bool) (hS : S.card = 3) :
    SixFaceCertificate.faceParams (sixFreeCode S) (sixFixedCode S a) = true := by
  have h0 : sixFreeCode S &&& sixFixedCode S a = 0#6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let k : Fin 6 := ⟨j,hj⟩
    change (_ &&& _ : BitVec 6).getLsbD k = (0#6).getLsbD k
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_zero,sixFreeCode,sixFixedCode,getLsbD_packBits]
    by_cases h : k ∈ S <;> simp [h]
  obtain ⟨q,rfl⟩ := sixTripleSet_complete S hS
  have h := certificate_validFree_axes q
  unfold SixFaceCertificate.faceParams at h ⊢
  simpa [h0] using h

theorem sixFreeCode_firstThree : sixFreeCode sixFirstThree = 7#6 := by decide

theorem sixTraceMask_standardFace :
    sixTraceMask (sixFace sixFirstThree (fun _ => false)) = 255#64 := by
  have h : sixTripleSet 0 = sixFirstThree := by decide
  rw [← h,sixTraceMask_zeroFace]
  rfl

end LeanPapers.DirectSums.DS
