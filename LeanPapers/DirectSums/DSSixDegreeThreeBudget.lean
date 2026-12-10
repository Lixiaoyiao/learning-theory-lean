import LeanPapers.DirectSums.DSSixDegreeThreeTwoFaces

/-! At a tag vertex of degree three, the slices own at least seven triples. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

private abbrev Rows := Finset (Fin 6 → Bool)

private noncomputable abbrev charge (W : Rows) := (shatteredBinaryTriples W).card

private theorem three_mem_union (W : Fin 3 → Rows) (i : Fin 3) : W i ⊆ W 0 ∪ W 1 ∪ W 2 := by
  intro w hw
  fin_cases i <;> simp_all [Finset.mem_union]

private theorem three_cover_subset {X Y Z : Rows} (hx : sixBoundary X ⊆ Y ∪ Z)
    (hm : ∀ w ∈ X, 3 ≤ (activeDirections X w).card) :
    (sixTraceMask X &&& ~~~SixFaceCertificate.hasDegreeFour (sixTraceMask X)) &&&
      (sixTraceMask Y ||| sixTraceMask Z) = sixTraceMask X &&& ~~~SixFaceCertificate.hasDegreeFour (sixTraceMask X) := by
  simpa only [sixCertificate_degreeFour,← sixTraceMask_boundary X hm, ← sixTraceMask_union] using
    sixTraceMask_and_of_subset hx

private theorem distinct_faces_of_disjoint_ownership {X Y : Rows} {S T : Finset (Fin 6)}
    {a b : Fin 6 → Bool} (hDis : Disjoint (shatteredBinaryTriples X) (shatteredBinaryTriples Y))
    (hS : S.card = 3) (hT : T.card = 3) (hX : sixFace S a ⊆ X) (hY : sixFace T b ⊆ Y) :
    sixFreeCode S ≠ sixFreeCode T := by
  intro he
  obtain rfl := sixFreeCode_injective he
  exact Finset.disjoint_left.mp hDis (sixFace_shatters hS hX) (sixFace_shatters hT hY)

private theorem normalized_three_face_cases (W : Fin 3 → Rows)
    (hNE : ∀ i, (W i).Nonempty) (hm : ∀ i w, w ∈ W i → 3 ≤ (activeDirections (W i) w).card)
    (hQ : sixNoFullQuartet (W 0 ∪ W 1 ∪ W 2))
    (hCover : ∀ i w, w ∈ sixBoundary (W i) → ∃ j, j ≠ i ∧ w ∈ W j)
    (hSep : Pairwise (fun i j => Disjoint (shatteredBinaryTriples (W i)) (shatteredBinaryTriples (W j))))
    (hFace0 : sixFace sixFirstThree (fun _ => false) ⊆ W 0)
    (hsmall : (charge (W 0) = 1 ∧ charge (W 1) = 2 ∧ (charge (W 2) = 2 ∨ charge (W 2) = 3)) ∨
      (charge (W 0) = 2 ∧ charge (W 1) = 2 ∧ charge (W 2) = 2)) : False := by
  classical
  let V (i : Fin 3) := sixTraceMask (W i)
  have hEach (i) := hQ.mono (three_mem_union W i)
  have hfirst : sixFirstThree.card = 3 := by decide
  have hC0 : sixBoundary (W 0) ⊆ W 1 ∪ W 2 := by
    intro w hw
    obtain ⟨j,hj,h⟩ := hCover 0 w hw
    fin_cases j <;> simp_all [Finset.mem_union]
  have hC1 : sixBoundary (W 1) ⊆ W 0 ∪ W 2 := by
    intro w hw
    obtain ⟨j,hj,h⟩ := hCover 1 w hw
    fin_cases j <;> simp_all [Finset.mem_union]
  have hC2 : sixBoundary (W 2) ⊆ W 0 ∪ W 1 := by
    intro w hw
    obtain ⟨j,hj,h⟩ := hCover 2 w hw
    fin_cases j <;> simp_all [Finset.mem_union]
  have hb0 := three_cover_subset hC0 (hm 0)
  have hb1 := three_cover_subset hC1 (hm 1)
  have hb2 := three_cover_subset hC2 (hm 2)
  have hq : SixFaceCertificate.omitsEveryQuartet (V 0 ||| V 1 ||| V 2) = true := by
    simpa only [sixCertificate_omitsQuartets, sixTraceMask_union, V] using hQ.omits
  have h12 : charge (W 1) = 2 := hsmall.elim (fun h => h.2.1) (fun h => h.2.1)
  obtain ⟨S,T,a,b,hS,hT,hST,h1⟩ := sixTrace_two_triples_is_two_faces (W 1) (hNE 1) (hm 1) (hEach 1) h12
  have hs : sixFace S a ⊆ W 1 := h1 ▸ Finset.subset_union_left
  have ht : sixFace T b ⊆ W 1 := h1 ▸ Finset.subset_union_right
  have hv1 : V 1 = SixFaceCertificate.fullFace (sixFreeCode S) (sixFixedCode S a) |||
      SixFaceCertificate.fullFace (sixFreeCode T) (sixFixedCode T b) := by
    simp only [V,h1,sixTraceMask_union,sixTraceMask_face]
  have hpS := sixCertificate_faceParams S a hS
  have hpT := sixCertificate_faceParams T b hT
  have hst : sixFreeCode S ≠ sixFreeCode T := fun he => hST (sixFreeCode_injective he)
  have sep {i j S T a b} (hij : i ≠ j) (hS : S.card = 3) (hT : T.card = 3)
      (hX : sixFace S a ⊆ W i) (hY : sixFace T b ⊆ W j) :=
    distinct_faces_of_disjoint_ownership (hSep hij) hS hT hX hY
  have firstSep {j T b} (hj : (0 : Fin 3) ≠ j) (hT : T.card = 3)
      (hY : sixFace T b ⊆ W j) : 7#6 ≠ sixFreeCode T := by
    simpa only [sixFreeCode_firstThree] using sep hj hfirst hT hFace0 hY
  have h01 := firstSep (j := 1) (by decide) hS hs
  have h02 := firstSep (j := 1) (by decide) hT ht
  have oneFace (h : charge (W 0) = 1) : V 0 = 255#64 := by
    have he : shatteredBinaryTriples (W 0) = {sixFirstThree} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (sixFace_shatters hfirst hFace0)) (by simpa only [Finset.card_singleton] using h.le)).symm
    obtain ⟨U,c,hU,hW⟩ := sixTrace_one_triple_is_face (W 0) (hNE 0) (hm 0) (hEach 0) h
    have hu : U = sixFirstThree := by
      simpa only [he,Finset.mem_singleton] using sixFace_shatters hU (hW ▸ Finset.Subset.rfl : sixFace U c ⊆ W 0)
    subst U
    have h' : sixFace sixFirstThree c ⊆ W 0 := hW ▸ Finset.Subset.rfl
    have hf := sixFace_eq_of_subset hfirst (hEach 0) h' hFace0
    change sixTraceMask (W 0) = 255#64
    rw [hW,hf,sixTraceMask_standardFace]
  by_cases h22 : charge (W 2) = 2
  · obtain ⟨U,K,c,d,hU,hK,hUK,h2⟩ := sixTrace_two_triples_is_two_faces (W 2) (hNE 2) (hm 2) (hEach 2) h22
    have hu : sixFace U c ⊆ W 2 := h2 ▸ Finset.subset_union_left
    have hk : sixFace K d ⊆ W 2 := h2 ▸ Finset.subset_union_right
    have hv2 : V 2 = SixFaceCertificate.fullFace (sixFreeCode U) (sixFixedCode U c) |||
        SixFaceCertificate.fullFace (sixFreeCode K) (sixFixedCode K d) := by
      simp only [V,h2,sixTraceMask_union,sixTraceMask_face]
    have hpU := sixCertificate_faceParams U c hU
    have hpK := sixCertificate_faceParams K d hK
    have huk : sixFreeCode U ≠ sixFreeCode K := fun he => hUK (sixFreeCode_injective he)
    have h03 := firstSep (j := 2) (by decide) hU hu
    have h04 := firstSep (j := 2) (by decide) hK hk
    have hsu := sep (i := 1) (j := 2) (by decide) hS hU hs hu
    have hsk := sep (i := 1) (j := 2) (by decide) hS hK hs hk
    have htu := sep (i := 1) (j := 2) (by decide) hT hU ht hu
    have htk := sep (i := 1) (j := 2) (by decide) hT hK ht hk
    rcases hsmall with h122 | h222
    · exact SixFaceCertificate.facetBudget122 (V 0) (V 1) (V 2) _ _ _ _ _ _ _ _
        hpS hpT hpU hpK h01 h02 h03 h04 hst hsu hsk htu htk huk (oneFace h122.1) hv1 hv2 hb0 hb1 hb2 hq
    · obtain ⟨L,f,hL,hNL,h0⟩ := sixTrace_two_triples_extend_face (W 0) (hm 0) (hEach 0) h222.1 hfirst hFace0
      have hl : sixFace L f ⊆ W 0 := h0 ▸ Finset.subset_union_right
      have hv0 : V 0 = 255#64 ||| SixFaceCertificate.fullFace (sixFreeCode L) (sixFixedCode L f) := by
        change sixTraceMask (W 0) = _
        rw [h0,sixTraceMask_union,sixTraceMask_standardFace,sixTraceMask_face]
      have hnL : 7#6 ≠ sixFreeCode L := by
        rw [← sixFreeCode_firstThree]
        exact fun he => hNL (sixFreeCode_injective he)
      exact SixFaceCertificate.facetBudget222 (V 0) (V 1) (V 2) _ _ _ _ _ _ _ _ _ _
        (sixCertificate_faceParams L f hL) hpS hpT hpU hpK hnL h01 h02 h03 h04
        (sep (i := 0) (j := 1) (by decide) hL hS hl hs) (sep (i := 0) (j := 1) (by decide) hL hT hl ht)
        (sep (i := 0) (j := 2) (by decide) hL hU hl hu) (sep (i := 0) (j := 2) (by decide) hL hK hl hk)
        hst hsu hsk htu htk huk hv0 hv1 hv2 hb0 hb1 hb2 hq
  · obtain ⟨h1a,h1b,h2⟩ := hsmall.resolve_right (fun h => h22 h.2.2)
    have h23 := h2.resolve_left h22
    have hd {i j : Fin 3} (hij : i ≠ j) :
        SixFaceCertificate.tripleSignature (V i) &&& SixFaceCertificate.tripleSignature (V j) = 0#20 := by
      simpa only [sixCertificate_signature] using sixTripleSignatures_and_eq_zero (hSep hij)
    have hbudget : SixFaceCertificate.countTriples (SixFaceCertificate.tripleSignature (V 0) |||
        SixFaceCertificate.tripleSignature (V 1) ||| SixFaceCertificate.tripleSignature (V 2)) ≤ 6#6 := by
      rw [sixCertificate_count, sixCertificate_signature, sixCertificate_signature, sixCertificate_signature]
      change (sixCountTriples (sixTripleSignature (V 0) ||| sixTripleSignature (V 1) ||| sixTripleSignature (V 2))).toNat ≤ 6
      have he := sixCountTriples_or_le (sixTripleSignature (V 0) ||| sixTripleSignature (V 1)) (sixTripleSignature (V 2))
      have hf := sixCountTriples_or_le (sixTripleSignature (V 0)) (sixTripleSignature (V 1))
      simp only [V,sixCountTriples_signature,h1a,h1b,h23] at he hf
      exact he.trans (Nat.add_le_add_right hf 3)
    exact SixFaceCertificate.facetBudget123 (V 0) (V 1) (V 2) _ _ _ _ (V 2) hpS hpT
      (sixTraceMask_ne_zero (hNE 2)) (sixCertificate_degreeThree (V 2) ▸ sixTraceMask_atLeastThree (W 2) (hm 2))
      h01 h02 hst (oneFace h1a) hv1 rfl hb0 hb1 hb2 hq
      (hd (i := 0) (j := 1) (by decide)) (hd (i := 0) (j := 2) (by decide)) (hd (i := 1) (j := 2) (by decide)) hbudget

private theorem degree_three_sorted_order (c : Fin 3 → ℕ) : ∃ e : Equiv.Perm (Fin 3),
    c (e 0) ≤ c (e 1) ∧ c (e 1) ≤ c (e 2) := by
  let s01 := Equiv.swap (0 : Fin 3) 1
  let s02 := Equiv.swap (0 : Fin 3) 2
  let s12 := Equiv.swap (1 : Fin 3) 2
  by_cases h : c 0 ≤ c 1
  · by_cases h' : c 1 ≤ c 2
    · exact ⟨Equiv.refl _,h,h'⟩
    · by_cases h'' : c 0 ≤ c 2
      · exact ⟨s12, h'', Nat.le_of_lt (Nat.lt_of_not_ge h')⟩
      · exact ⟨s12.trans s02, Nat.le_of_lt (Nat.lt_of_not_ge h''), h⟩
  · by_cases h' : c 0 ≤ c 2
    · exact ⟨s01,Nat.le_of_lt (Nat.lt_of_not_ge h),h'⟩
    · by_cases h'' : c 1 ≤ c 2
      · exact ⟨s02.trans s12,h'',Nat.le_of_lt (Nat.lt_of_not_ge h')⟩
      · exact ⟨s02,Nat.le_of_lt (Nat.lt_of_not_ge h''),Nat.le_of_lt (Nat.lt_of_not_ge h)⟩

set_option maxHeartbeats 2500000 in
theorem six_degree_three_vertex_budget (W : Fin 3 → Finset (Fin 6 → Bool))
    (hNE : ∀ i, (W i).Nonempty) (hm : ∀ i w, w ∈ W i → 3 ≤ (activeDirections (W i) w).card)
    (hQ : sixNoFullQuartet (W 0 ∪ W 1 ∪ W 2))
    (hCover : ∀ i w, w ∈ sixBoundary (W i) → ∃ j, j ≠ i ∧ w ∈ W j)
    (hSep : Pairwise (fun i j => Disjoint (shatteredBinaryTriples (W i)) (shatteredBinaryTriples (W j)))) :
    7 ≤ ∑ i, (shatteredBinaryTriples (W i)).card := by
  classical
  by_contra! hTooFew
  obtain ⟨e,h01,h12⟩ := degree_three_sorted_order (fun i => charge (W i))
  let U (i : Fin 3) := W (e i)
  change charge (U 0) ≤ charge (U 1) at h01
  change charge (U 1) ≤ charge (U 2) at h12
  have hSum : charge (U 0) + charge (U 1) + charge (U 2) < 7 := by
    have h := hTooFew
    change (∑ i, charge (W i)) < 7 at h
    rw [← Equiv.sum_comp e (fun i => charge (W i))] at h
    simpa only [Fin.sum_univ_three] using h
  have hOwn (i : Fin 3) : 1 ≤ charge (U i) := Finset.card_pos.mpr
    (sixTrace_has_shattered_triple (U i) (hNE (e i)) (hm (e i))
      (fun q => hQ.mono (three_mem_union W (e i)) ⟨_,sixQuartetCoords_injective q⟩))
  have hSmallest : charge (U 0) ≤ 2 := by have := hOwn 0; omega
  have hNotTwoOnes : ¬(charge (U 0) = 1 ∧ charge (U 1) = 1) := by
    intro h
    exact six_degree_three_vertex_at_most_one_budget_one W hNE hm
      (fun i => hQ.mono (three_mem_union W i)) hCover hSep (e.injective.ne (by decide : (0 : Fin 3) ≠ 1)) h.1 h.2
  have hCases : (charge (U 0) = 1 ∧ charge (U 1) = 2 ∧ (charge (U 2) = 2 ∨ charge (U 2) = 3)) ∨
      (charge (U 0) = 2 ∧ charge (U 1) = 2 ∧ charge (U 2) = 2) := by
    have := hOwn 0
    omega
  obtain ⟨w,hw⟩ := hNE (e 0)
  obtain ⟨S,hS,hFace⟩ := sixFace_subset_for_row hw (hm (e 0)) (hQ.mono (three_mem_union W (e 0))) hSmallest
  obtain ⟨r,hr⟩ := exists_sixPerm_map_to_first_three hS
  let F (i : Fin 3) := sixRelabelTrace r w (U i)
  have hF0 : sixFace sixFirstThree (fun _ => false) ⊆ F 0 := by
    rw [← hr, ← sixRelabel_self r w, ← sixRelabelTrace_face]
    exact (sixRelabelTrace_subset_iff r w _ _).mpr hFace
  have hU : U 0 ∪ U 1 ∪ U 2 ⊆ W 0 ∪ W 1 ∪ W 2 :=
    Finset.union_subset (Finset.union_subset (three_mem_union W _) (three_mem_union W _)) (three_mem_union W _)
  have hFQ : sixNoFullQuartet (F 0 ∪ F 1 ∪ F 2) := by
    simpa only [sixRelabelTrace_union, F] using (hQ.mono hU).relabel r w
  have hFCover (i : Fin 3) (v : Fin 6 → Bool) (hv : v ∈ sixBoundary (F i)) :
      ∃ j, j ≠ i ∧ v ∈ F j := by
    obtain ⟨u,rfl⟩ := (sixRelabel r w).surjective v
    have hv' : u ∈ sixBoundary (W (e i)) := by
      simpa only [F, U, sixBoundary, sixRelabel_tightBoundary,sixRelabel_mem_trace_iff] using hv
    obtain ⟨j,hj,hu⟩ := hCover (e i) u hv'
    refine ⟨e.symm j,fun he => hj (by simpa using congrArg e he),?_⟩
    simpa only [F,U,Equiv.apply_symm_apply,sixRelabel_mem_trace_iff]
  exact normalized_three_face_cases F
    (fun i => (hNE (e i)).map) (fun i => sixRelabel_min_three (U i) r w (hm (e i))) hFQ hFCover
    (fun i j hij => (sixRelabel_shatteredBinaryTriples_disjoint_iff (U i) (U j) r w).mpr (hSep (e.injective.ne hij))) hF0
    (by simpa only [F, sixRelabel_shatteredBinaryTriples_card] using hCases)

end LeanPapers.DirectSums.DS
