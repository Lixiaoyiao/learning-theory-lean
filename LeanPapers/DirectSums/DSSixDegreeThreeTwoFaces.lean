import LeanPapers.DirectSums.DSDegreeFourGeometry
import LeanPapers.DirectSums.DSSixFaces

/-! Two distinct full faces cannot be incident to the same degree-three tag vertex
if each slice has disjoint ownership of its shattered coordinate triples. -/

namespace LeanPapers.DirectSums.DS

/-- The symmetric difference of two full faces with different free
triples still shatters the first free triple. -/
theorem sixFace_symmDiff_shatters {A B : Finset (Fin 6 → Bool)}
    {S T : Finset (Fin 6)} {a b : Fin 6 → Bool}
    (hA : IsSixFace A S a) (hB : IsSixFace B T b)
    (hS : S.card = 3) (hT : T.card = 3) (hST : S ≠ T) :
    S ∈ shatteredBinaryTriples ((A \ B) ∪ (B \ A)) := by
  classical
  rw [mem_shatteredBinaryTriples_iff]
  refine ⟨hS,?_⟩
  have notSubset : ¬ T ⊆ S := fun h => hST (Finset.eq_of_subset_of_card_le h (hS.trans hT.symm).le).symm
  obtain ⟨j,hjT,hjS⟩ := Finset.not_subset.mp notSubset
  intro p
  have own : S ∈ shatteredBinaryTriples A := by simp [isSixFace_shatteredTriples hA hS]
  obtain ⟨u,hu,hfit⟩ := ((mem_shatteredBinaryTriples_iff A S).mp own).2 p
  by_cases hBu : u ∈ B
  · refine ⟨sixFlip u j, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_,?_⟩), ?_⟩
    · apply (hB _).mpr
      intro i hi
      have he : i ≠ j := fun he => hi (he.symm ▸ hjT)
      rw [sixFlip,Function.update_of_ne he]
      exact (hB u).mp hBu i hi
    · intro hAflip
      have hf := (hA _).mp hAflip j hjS
      simp only [sixFlip,Function.update_self,(hA u).mp hu j hjS] at hf
      cases hb : a j <;> simp only [hb,Bool.not_false,Bool.not_true] at hf <;> contradiction
    · intro i
      have he : i.val ≠ j := fun he => hjS (he ▸ i.property)
      rw [sixFlip,Function.update_of_ne he]
      exact hfit i
  · exact ⟨u,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,hBu⟩),hfit⟩

private theorem degreeThree_other_index : ∀ i j : Fin 3, i ≠ j →
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ i → l ≠ j → l = k := by decide

/-- At a degree-three tag vertex, two of its three incident slices cannot
both own exactly one shattered triple. -/
theorem six_degree_three_vertex_at_most_one_budget_one (W : Fin 3 → Finset (Fin 6 → Bool))
    (hNE : ∀ i, (W i).Nonempty)
    (hm : ∀ i, ∀ w ∈ W i, 3 ≤ (activeDirections (W i) w).card)
    (hQ : ∀ i, sixNoFullQuartet (W i))
    (hCover : ∀ i w, w ∈ sixBoundary (W i) → ∃ j, j ≠ i ∧ w ∈ W j)
    (hSep : Pairwise (fun i j => Disjoint (shatteredBinaryTriples (W i)) (shatteredBinaryTriples (W j))))
    {i j : Fin 3} (hij : i ≠ j)
    (hi : (shatteredBinaryTriples (W i)).card = 1)
    (hj : (shatteredBinaryTriples (W j)).card = 1) : False := by
  classical
  obtain ⟨k,hki,hkj,hUnique⟩ := degreeThree_other_index i j hij
  obtain ⟨S,a,hS,hEqA⟩ := sixTrace_one_triple_is_face _ (hNE i) (hm i) (hQ i) hi
  obtain ⟨T,b,hT,hEqB⟩ := sixTrace_one_triple_is_face _ (hNE j) (hm j) (hQ j) hj
  have hA : IsSixFace (W i) S a := fun _ => by rw [hEqA,mem_sixFace]
  have hB : IsSixFace (W j) T b := fun _ => by rw [hEqB,mem_sixFace]
  have hSigA := isSixFace_shatteredTriples hA hS
  have hSigB := isSixFace_shatteredTriples hB hT
  have hST : S ≠ T := by simpa only [hSigA,hSigB,Finset.disjoint_singleton] using hSep hij
  have hIn : (W i \ W j) ∪ (W j \ W i) ⊆ W k := by
    intro w hw
    simp only [Finset.mem_union,Finset.mem_sdiff] at hw
    rcases hw with ⟨hw,hNot⟩ | ⟨hw,hNot⟩
    · obtain ⟨l,hli,hl⟩ := hCover i w ((isSixFace_boundary hA hS).symm ▸ hw)
      have hlj : l ≠ j := fun he => hNot (he ▸ hl)
      exact hUnique l hli hlj ▸ hl
    · obtain ⟨l,hlj,hl⟩ := hCover j w ((isSixFace_boundary hB hT).symm ▸ hw)
      have hli : l ≠ i := fun he => hNot (he ▸ hl)
      exact hUnique l hli hlj ▸ hl
  exact Finset.disjoint_left.mp (hSep hki)
    (shatteredBinaryTriples_mono hIn (sixFace_symmDiff_shatters hA hB hS hT hST)) (by simp [hSigA])

end LeanPapers.DirectSums.DS

