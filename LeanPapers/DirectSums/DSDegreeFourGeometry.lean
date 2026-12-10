import LeanPapers.DirectSums.DSDegreeFourCircuit
import LeanPapers.DirectSums.DSSixBoundaryMasks
import LeanPapers.DirectSums.DSSixRelabel

/-! Interpret the degree-four finite check on actual six-bit faces. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

private theorem boolBitsEq (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- A complete six-dimensional cube face with free coordinates (S)
and with the other coordinates fixed by the word (a). -/
def IsSixFace (W : Finset (Fin 6 → Bool)) (S : Finset (Fin 6)) (a : Fin 6 → Bool) : Prop :=
  ∀ u, u ∈ W ↔ ∀ i ∉ S, u i = a i

/-- The set of words belonging to just one of three slices. -/
def degreeFourOnceRows (A B C : Finset (Fin 6 → Bool)) : Finset (Fin 6 → Bool) :=
  (A \ (B ∪ C)) ∪ (B \ (A ∪ C)) ∪ (C \ (A ∪ B))

private theorem isSixFace_mem_shattered_iff {W : Finset (Fin 6 → Bool)}
    {S T : Finset (Fin 6)} {a : Fin 6 → Bool} (hW : IsSixFace W S a) :
    T ∈ shatteredBinaryTriples W ↔ T.card = 3 ∧ T ⊆ S := by
  classical
  simp only [shatteredBinaryTriples,Finset.mem_filter,Finset.mem_powersetCard,
    Finset.subset_univ,true_and]
  apply and_congr_right_iff.mpr
  intro _
  constructor
  · intro h i hi
    let p (j : ↥T) := !(a j.val)
    obtain ⟨u,hu,hFit⟩ := h p
    by_contra hn
    have h₀ := (hW _).mp hu i hn
    have h₁ := hFit ⟨i,hi⟩
    change u i = !(a i) at h₁
    rw [h₀] at h₁
    cases hbit : a i <;> simp only [hbit,Bool.not_false,Bool.not_true] at h₁ <;> contradiction
  · intro h p
    let u (i : Fin 6) := if hi : i ∈ T then p ⟨i,hi⟩ else a i
    refine ⟨u,(hW u).mpr ?_,fun i => dif_pos i.property⟩
    intro i hi
    exact dif_neg (fun ht => hi (h ht))

theorem isSixFace_shatteredTriples {W : Finset (Fin 6 → Bool)}
    {S : Finset (Fin 6)} {a : Fin 6 → Bool} (hW : IsSixFace W S a) (hS : S.card = 3) :
    shatteredBinaryTriples W = {S} := by
  ext T
  rw [isSixFace_mem_shattered_iff hW,Finset.mem_singleton]
  exact ⟨fun h => Finset.eq_of_subset_of_card_le h.2 (hS.trans h.1.symm).le,
    fun h => by subst T; exact ⟨hS,Finset.Subset.rfl⟩⟩

theorem isSixFace_boundary {W : Finset (Fin 6 → Bool)}
    {S : Finset (Fin 6)} {a : Fin 6 → Bool} (hW : IsSixFace W S a) (hS : S.card = 3) :
    sixBoundary W = W := by
  ext w
  rw [mem_sixBoundary]
  refine ⟨And.left,fun hw => ⟨hw,?_⟩⟩
  have he : activeDirections W w = S := by
    ext j
    rw [mem_activeDirections_iff_sixFlip hw,hW]
    constructor
    · intro h
      by_contra hn
      have hh := h j hn
      simp only [sixFlip,Function.update_self] at hh
      have eq := (hW w).mp hw j hn
      rw [eq] at hh
      cases a j <;> simp_all
    · intro hj i hi
      have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
      rw [sixFlip,Function.update_of_ne hne]
      exact (hW w).mp hw i hi
  rw [he,hS]

private theorem markedSixFace_traceMask {W : Finset (Fin 6 → Bool)}
    (q : Fin 20) (a : Fin 6 → Bool) (hW : IsSixFace W (sixTripleSet q)ᶜ a) :
    sixTraceMask W = sixTriplePatternMask q (packBits (fun j => a (sixTripleCoords q j))).toFin := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  let i : Fin 64 := ⟨n,hn⟩
  change (sixTraceMask W).getLsbD i = (sixTriplePatternMask q _).getLsbD i
  have hLeft : (sixTraceMask W).getLsbD i = true ↔
      ∀ j : Fin 3, decodeSix i (sixTripleCoords q j) = a (sixTripleCoords q j) := by
    rw [sixTraceMask_bit,hW]
    constructor
    · intro h j
      exact h _ (by
        simp only [Finset.mem_compl,not_not]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · intro h j hj
      rw [Finset.mem_compl,not_not] at hj
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
      exact h k
  have hRight : (sixTriplePatternMask q (packBits (fun j => a (sixTripleCoords q j))).toFin).getLsbD i =
      true ↔ ∀ j : Fin 3, decodeSix i (sixTripleCoords q j) = a (sixTripleCoords q j) := by
    rw [sixTriplePatternMask_spec]
    change (∀ j : Fin 3, decodeSix i (sixTripleCoords q j) =
      (packBits (fun k => a (sixTripleCoords q k))).getLsbD j) ↔ _
    simp only [getLsbD_packBits]
  exact boolBitsEq _ _ (hLeft.trans hRight.symm)

private theorem sixTraceMask_sdiff (W Z : Finset (Fin 6 → Bool)) :
    sixTraceMask (W \ Z) = sixTraceMask W &&& ~~~sixTraceMask Z := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  let i : Fin 64 := ⟨n,hn⟩
  change (sixTraceMask (W \ Z)).getLsbD i =
    (sixTraceMask W &&& ~~~sixTraceMask Z).getLsbD i
  apply boolBitsEq _ _
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and,
    Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,sixTraceMask_bit,Finset.mem_sdiff]
  exact and_congr_right (fun _ => not_congr (sixTraceMask_bit (W := Z) i).symm)

private theorem degreeFourOnceMask_trace (A B C : Finset (Fin 6 → Bool)) :
    sixTraceMask (degreeFourOnceRows A B C) =
      degreeFourOnceMask (sixTraceMask A) (sixTraceMask B) (sixTraceMask C) := by
  simp only [degreeFourOnceRows,degreeFourOnceMask,sixTraceMask_sdiff,sixTraceMask_union]

private theorem sixTriplePresent_trace (W : Finset (Fin 6 → Bool)) (q : Fin 20) :
    sixTriplePresent (sixTraceMask W) q = true ↔ sixTripleSet q ∈ shatteredBinaryTriples W := by
  simpa only [sixTripleSignature,getLsbD_packBits] using sixTripleSignature_bit W q

private theorem degreeFourOwned_iff (a b c i : Fin 20) :
    degreeFourOwned a b c i = true ↔
      sixTripleSet i ∈ ({(sixTripleSet a)ᶜ,(sixTripleSet b)ᶜ,(sixTripleSet c)ᶜ} :
        Finset (Finset (Fin 6))) := by
  simp only [degreeFourOwned,decide_eq_true_eq,Finset.mem_insert,Finset.mem_singleton]

private theorem masked_face_packed_statement
    {A B C : Finset (Fin 6 → Bool)} {q r : Fin 20} {b c : Fin 6 → Bool}
    (hA : IsSixFace A (sixTripleSet 19)ᶜ (fun _ => false))
    (hB : IsSixFace B (sixTripleSet q)ᶜ b)
    (hC : IsSixFace C (sixTripleSet r)ᶜ c)
    (h₁ : q ≠ 19) (h₂ : r ≠ 19) (h₃ : q ≠ r)
    (hNo : Disjoint (shatteredBinaryTriples (degreeFourOnceRows A B C))
      ({(sixTripleSet 19)ᶜ,(sixTripleSet q)ᶜ,(sixTripleSet r)ᶜ} : Finset (Finset (Fin 6)))) :
    shatteredBinaryTriples (A ∪ B ∪ C) ⊆
      ({(sixTripleSet 19)ᶜ,(sixTripleSet q)ᶜ,(sixTripleSet r)ᶜ} : Finset (Finset (Fin 6))) := by
  classical
  let p := (packBits (fun j => b (sixTripleCoords q j))).toFin
  let s := (packBits (fun j => c (sixTripleCoords r j))).toFin
  have hA' : sixTraceMask A = sixTriplePatternMask 19 0 := by
    rw [markedSixFace_traceMask 19 _ hA]
    rfl
  have hB' : sixTraceMask B = sixTriplePatternMask q p := markedSixFace_traceMask q b hB
  have hC' : sixTraceMask C = sixTriplePatternMask r s := markedSixFace_traceMask r c hC
  have hMask : sixTraceMask (degreeFourOnceRows A B C) =
      degreeFourOnceMask (sixTriplePatternMask 19 0) (sixTriplePatternMask q p) (sixTriplePatternMask r s) := by
    rw [degreeFourOnceMask_trace,hA',hB',hC']
  have hOnce (i : Fin 20) (hi : degreeFourOwned 19 q r i = true) :
      sixTriplePresent (degreeFourOnceMask (sixTriplePatternMask 19 0)
        (sixTriplePatternMask q p) (sixTriplePatternMask r s)) i = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    rw [← hMask] at he
    exact Finset.disjoint_left.mp hNo ((sixTriplePresent_trace _ i).mp he)
      ((degreeFourOwned_iff _ _ _ _).mp hi)
  intro S hS
  have hCard : S.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  obtain ⟨i,rfl⟩ := sixTripleSet_complete S hCard
  apply (degreeFourOwned_iff _ _ _ _).mp
  apply degreeFour_normalized_three_face_certificate q r p s h₁ h₂ h₃ hOnce i
  have hh := (sixTriplePresent_trace _ i).mpr hS
  rwa [sixTraceMask_union,sixTraceMask_union,hA',hB',hC'] at hh

private theorem sixRelabel_isSixFace (e : Equiv.Perm (Fin 6)) (m a : Fin 6 → Bool)
    {W : Finset (Fin 6 → Bool)} {S : Finset (Fin 6)} (hW : IsSixFace W S a) :
    IsSixFace (sixRelabelTrace e m W) (S.map e.toEmbedding) (sixRelabel e m a) := by
  intro u
  obtain ⟨v,rfl⟩ := (sixRelabel e m).surjective u
  rw [sixRelabel_mem_trace_iff,hW]
  have hMem (i : Fin 6) : e i ∈ S.map e.toEmbedding ↔ i ∈ S := by
    constructor
    · intro h
      obtain ⟨j,hj,hij⟩ := Finset.mem_map.mp h
      exact e.injective hij ▸ hj
    · exact fun h => Finset.mem_map.mpr ⟨i,h,rfl⟩
  have hEq (i : Fin 6) : sixRelabel e m v (e i) = sixRelabel e m a (e i) ↔ v i = a i := by
    change (v (e.symm (e i)) ^^ m (e.symm (e i))) = (a (e.symm (e i)) ^^ m (e.symm (e i))) ↔ _
    simp only [Equiv.symm_apply_apply,Bool.xor_left_inj]
  constructor
  · intro hv j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (hEq i).mpr (hv i (fun hi => hj ((hMem i).mpr hi)))
  · exact fun hv i hi => (hEq i).mp (hv (e i) (fun h => hi ((hMem i).mp h)))

private theorem sixCoordinate_permutation_of_card_eq {S T : Finset (Fin 6)}
    (h : S.card = T.card) : ∃ e : Equiv.Perm (Fin 6), S.map e.toEmbedding = T := by
  classical
  let f : ↥S ≃ ↥T := Classical.choice (Fintype.card_eq.mp (by simpa using h))
  let e := f.extendSubtype
  refine ⟨e,?_⟩
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  constructor
  · intro hi
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hi
    exact e.injective he ▸ f.extendSubtype_mem u hu
  · intro hi
    have hu : i ∈ S := by
      by_contra hn
      exact f.extendSubtype_not_mem i hn hi
    exact Finset.mem_map.mpr ⟨i,hu,rfl⟩

private theorem sixRelabel_once (e : Equiv.Perm (Fin 6)) (m : Fin 6 → Bool)
    (A B C : Finset (Fin 6 → Bool)) :
    degreeFourOnceRows (sixRelabelTrace e m A) (sixRelabelTrace e m B) (sixRelabelTrace e m C) =
      sixRelabelTrace e m (degreeFourOnceRows A B C) := by
  ext w
  obtain ⟨u,rfl⟩ := (sixRelabel e m).surjective w
  rw [sixRelabel_mem_trace_iff]
  simp only [degreeFourOnceRows,Finset.mem_union,Finset.mem_sdiff,sixRelabel_mem_trace_iff]

/-- Geometric form of the verified local three-face check. If the
exactly-once words shatter no owned triple, their union shatters no
new triple. -/
theorem degreeFour_three_faces_no_unowned {A B C : Finset (Fin 6 → Bool)}
    {S T U : Finset (Fin 6)} {a b c : Fin 6 → Bool}
    (hA : IsSixFace A S a) (hB : IsSixFace B T b) (hC : IsSixFace C U c)
    (hS : S.card = 3) (hT : T.card = 3) (hU : U.card = 3)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U)
    (hNo : Disjoint (shatteredBinaryTriples (degreeFourOnceRows A B C)) ({S,T,U} :
      Finset (Finset (Fin 6)))) :
    shatteredBinaryTriples (A ∪ B ∪ C) ⊆ ({S,T,U} : Finset (Finset (Fin 6))) := by
  classical
  obtain ⟨e,he⟩ := sixCoordinate_permutation_of_card_eq
    (S := S) (T := (sixTripleSet 19)ᶜ) (by simp [hS,Finset.card_compl,sixTripleSet_card])
  let A' := sixRelabelTrace e a A
  let B' := sixRelabelTrace e a B
  let C' := sixRelabelTrace e a C
  let T' := T.map e.toEmbedding
  let U' := U.map e.toEmbedding
  have hA' : IsSixFace A' (sixTripleSet 19)ᶜ (fun _ => false) := by
    have h := sixRelabel_isSixFace e a a hA
    rw [he,sixRelabel_self] at h
    exact h
  obtain ⟨j,hj⟩ := sixTripleSet_complete T'ᶜ (by simp [T',Finset.card_compl,hT])
  obtain ⟨k,hk⟩ := sixTripleSet_complete U'ᶜ (by simp [U',Finset.card_compl,hU])
  have hT' : (sixTripleSet j)ᶜ = T' := by rw [hj,compl_compl]
  have hU' : (sixTripleSet k)ᶜ = U' := by rw [hk,compl_compl]
  have hB' : IsSixFace B' (sixTripleSet j)ᶜ (sixRelabel e a b) :=
    hT'.symm ▸ sixRelabel_isSixFace e a b hB
  have hC' : IsSixFace C' (sixTripleSet k)ᶜ (sixRelabel e a c) :=
    hU'.symm ▸ sixRelabel_isSixFace e a c hC
  have h₁ : j ≠ 19 := fun h => hST (Finset.map_injective _ (he.trans (h ▸ hT')))
  have h₂ : k ≠ 19 := fun h => hSU (Finset.map_injective _ (he.trans (h ▸ hU')))
  have h₃ : j ≠ k := fun h => hTU (Finset.map_injective _ (hT'.symm.trans (h ▸ hU')))
  have hNo' : Disjoint (shatteredBinaryTriples (degreeFourOnceRows A' B' C'))
      ({(sixTripleSet 19)ᶜ,(sixTripleSet j)ᶜ,(sixTripleSet k)ᶜ} : Finset (Finset (Fin 6))) := by
    rw [hT',hU',← he]
    change Disjoint (shatteredBinaryTriples (degreeFourOnceRows
      (sixRelabelTrace e a A) (sixRelabelTrace e a B) (sixRelabelTrace e a C))) _
    rw [sixRelabel_once,sixRelabel_shatteredBinaryTriples]
    let E : Finset (Fin 6) ↪ Finset (Fin 6) := ⟨fun K => K.map e.toEmbedding, Finset.map_injective _⟩
    change Disjoint ((shatteredBinaryTriples (degreeFourOnceRows A B C)).map E) _
    have heSet : ({S,T,U} : Finset (Finset (Fin 6))).map E = {S.map e.toEmbedding,T',U'} := by
      simp [E,T',U']
    rw [← heSet,Finset.disjoint_map]
    exact hNo
  have hCheck := masked_face_packed_statement hA' hB' hC' h₁ h₂ h₃ hNo'
  intro R hR
  have hR' : R.map e.toEmbedding ∈ shatteredBinaryTriples (A' ∪ B' ∪ C') := by
    have hu : A' ∪ B' ∪ C' = sixRelabelTrace e a (A ∪ B ∪ C) := by
      simp only [A',B',C',sixRelabelTrace,Finset.map_union]
    rw [hu]
    exact (shatteredBinaryTriple_relabel_iff _ e a R).mpr hR
  have hMem := hCheck hR'
  rw [hT',hU',← he] at hMem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hMem ⊢
  rcases hMem with h | h | h
  · exact Or.inl (Finset.map_injective _ h)
  · exact Or.inr (Or.inl (Finset.map_injective _ h))
  · exact Or.inr (Or.inr (Finset.map_injective _ h))

/-- Three full faces cannot meet the fourth slice's coverage
requirements if the fourth slice's boundary shatters a triple. -/
theorem degreeFour_three_faces_coverage_contradiction {A B C D : Finset (Fin 6 → Bool)}
    {S T U : Finset (Fin 6)} {a b c : Fin 6 → Bool}
    (hA : IsSixFace A S a) (hB : IsSixFace B T b) (hC : IsSixFace C U c)
    (hS : S.card = 3) (hT : T.card = 3) (hU : U.card = 3)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U)
    (hOnce : degreeFourOnceRows A B C ⊆ D)
    (hBoundary : sixBoundary D ⊆ A ∪ B ∪ C)
    (hD : Disjoint (shatteredBinaryTriples D) ({S,T,U} : Finset (Finset (Fin 6))))
    (hOwn : (shatteredBinaryTriples (sixBoundary D)).Nonempty) : False := by
  classical
  have hOnceD := shatteredBinaryTriples_mono hOnce
  have hNo : Disjoint (shatteredBinaryTriples (degreeFourOnceRows A B C)) ({S,T,U} :
      Finset (Finset (Fin 6))) := Finset.disjoint_left.mpr
    (fun _ h₀ h₁ => Finset.disjoint_left.mp hD (hOnceD h₀) h₁)
  obtain ⟨R,hR⟩ := hOwn
  have hNew := degreeFour_three_faces_no_unowned hA hB hC hS hT hU hST hSU hTU hNo
    (shatteredBinaryTriples_mono hBoundary hR)
  exact Finset.disjoint_left.mp hD (shatteredBinaryTriples_mono (Finset.filter_subset _ _) hR) hNew

end LeanPapers.DirectSums.DS

