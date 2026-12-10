import LeanPapers.DirectSums.DSDegreeFourGeometry
import LeanPapers.DirectSums.DSSixFaces

/-! The local triple charge at a degree-four tag vertex. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

private theorem degreeFour_small_reorder : ∀ d : Fin 4 → Fin 6,
    (∀ i, 1 ≤ (d i).val) → (∑ i, (d i).val) ≤ 5 →
      ∃ e : Equiv.Perm (Fin 4),
        (d (e 0)).val = 1 ∧ (d (e 1)).val = 1 ∧ (d (e 2)).val = 1 ∧ (d (e 3)).val ≤ 2 := by
  native_decide

private theorem degreeFour_three_budget_one_impossible (W : Fin 4 → Finset (Fin 6 → Bool))
    (hNE : ∀ i, (W i).Nonempty)
    (hm : ∀ i, ∀ w ∈ W i, 3 ≤ (activeDirections (W i) w).card)
    (hQ : ∀ i, sixNoFullQuartet (W i))
    (hCover : ∀ i w, w ∈ sixBoundary (W i) → ∃ j, j ≠ i ∧ w ∈ W j)
    (hSep : Pairwise (fun i j => Disjoint (shatteredBinaryTriples (W i)) (shatteredBinaryTriples (W j))))
    (h₀ : (shatteredBinaryTriples (W 0)).card = 1)
    (h₁ : (shatteredBinaryTriples (W 1)).card = 1)
    (h₂ : (shatteredBinaryTriples (W 2)).card = 1)
    (h₃ : (shatteredBinaryTriples (W 3)).card ≤ 2) : False := by
  classical
  have getFace (i : Fin 4) (hi : (shatteredBinaryTriples (W i)).card = 1) :
      ∃ (S : Finset (Fin 6)) (a : Fin 6 → Bool), S.card = 3 ∧ IsSixFace (W i) S a := by
    obtain ⟨S,a,hS,hEq⟩ := sixTrace_one_triple_is_face _ (hNE i) (hm i) (hQ i) hi
    exact ⟨S,a,hS,fun w => by rw [hEq,mem_sixFace]⟩
  obtain ⟨S,a,hS,hA⟩ := getFace 0 h₀
  obtain ⟨T,b,hT,hB⟩ := getFace 1 h₁
  obtain ⟨U,c,hU,hC⟩ := getFace 2 h₂
  have hSigA := isSixFace_shatteredTriples hA hS
  have hSigB := isSixFace_shatteredTriples hB hT
  have hSigC := isSixFace_shatteredTriples hC hU
  have different {i j : Fin 4} {P R : Finset (Fin 6)}
      (hn : i ≠ j) (hP : shatteredBinaryTriples (W i) = {P})
      (hR : shatteredBinaryTriples (W j) = {R}) : P ≠ R := by
    have h := hSep hn
    simpa only [hP,hR,Finset.disjoint_singleton] using h
  have hOut (i : Fin 4) (w : Fin 6 → Bool) (hw : w ∈ sixBoundary (W i))
      (hf : ∀ j, j ≠ i → j ≠ 3 → w ∉ W j) : w ∈ W 3 := by
    obtain ⟨j,hj,hjw⟩ := hCover i w hw
    by_cases hj₃ : j = 3
    · exact hj₃ ▸ hjw
    · exact False.elim (hf j hj hj₃ hjw)
  have hOnce : degreeFourOnceRows (W 0) (W 1) (W 2) ⊆ W 3 := by
    intro w hw
    simp only [degreeFourOnceRows,Finset.mem_union,Finset.mem_sdiff] at hw
    rcases hw with (⟨hw,hno⟩ | ⟨hw,hno⟩) | ⟨hw,hno⟩
    · apply hOut 0 w ((isSixFace_boundary hA hS).symm ▸ hw)
      intro j hj hj₃ hjw
      fin_cases j
      · exact hj rfl
      · exact hno (Or.inl hjw)
      · exact hno (Or.inr hjw)
      · exact hj₃ rfl
    · apply hOut 1 w ((isSixFace_boundary hB hT).symm ▸ hw)
      intro j hj hj₃ hjw
      fin_cases j
      · exact hno (Or.inl hjw)
      · exact hj rfl
      · exact hno (Or.inr hjw)
      · exact hj₃ rfl
    · apply hOut 2 w ((isSixFace_boundary hC hU).symm ▸ hw)
      intro j hj hj₃ hjw
      fin_cases j
      · exact hno (Or.inl hjw)
      · exact hno (Or.inr hjw)
      · exact hj rfl
      · exact hj₃ rfl
  have hBoundary : sixBoundary (W 3) ⊆ W 0 ∪ W 1 ∪ W 2 := by
    intro w hw
    obtain ⟨j,hj,hjw⟩ := hCover 3 w hw
    simp only [Finset.mem_union]
    fin_cases j
    · exact Or.inl (Or.inl hjw)
    · exact Or.inl (Or.inr hjw)
    · exact Or.inr hjw
    · exact False.elim (hj rfl)
  have hDis : Disjoint (shatteredBinaryTriples (W 3)) ({S,T,U} : Finset (Finset (Fin 6))) := by
    apply Finset.disjoint_left.mpr
    intro P hp hP
    simp only [Finset.mem_insert,Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (hSep (show (3:Fin 4) ≠ 0 by decide)) hp (by simp [hSigA])
    · exact Finset.disjoint_left.mp (hSep (show (3:Fin 4) ≠ 1 by decide)) hp (by simp [hSigB])
    · exact Finset.disjoint_left.mp (hSep (show (3:Fin 4) ≠ 2 by decide)) hp (by simp [hSigC])
  exact degreeFour_three_faces_coverage_contradiction hA hB hC hS hT hU
    (different (show (0:Fin 4) ≠ 1 by decide) hSigA hSigB)
    (different (show (0:Fin 4) ≠ 2 by decide) hSigA hSigC)
    (different (show (1:Fin 4) ≠ 2 by decide) hSigB hSigC)
    hOnce hBoundary hDis (sixBoundary_owns_triple_of_budget_two _ (hNE 3) (hm 3) (hQ 3) h₃)

/-- Four nonempty slices around a tag value with four neighbors need at least
six shattered triples in total. -/
theorem six_degree_four_vertex_budget (W : Fin 4 → Finset (Fin 6 → Bool))
    (hNE : ∀ i, (W i).Nonempty)
    (hm : ∀ i, ∀ w ∈ W i, 3 ≤ (activeDirections (W i) w).card)
    (hQ : ∀ i, sixNoFullQuartet (W i))
    (hCover : ∀ i w, w ∈ sixBoundary (W i) → ∃ j, j ≠ i ∧ w ∈ W j)
    (hSep : Pairwise (fun i j => Disjoint (shatteredBinaryTriples (W i)) (shatteredBinaryTriples (W j)))) :
    6 ≤ ∑ i, (shatteredBinaryTriples (W i)).card := by
  classical
  by_contra! hSmall
  have hEach (i : Fin 4) : (shatteredBinaryTriples (W i)).card < 6 :=
    lt_of_le_of_lt (Finset.single_le_sum (fun k _ => Nat.zero_le (shatteredBinaryTriples (W k)).card)
      (Finset.mem_univ i)) hSmall
  let d (i : Fin 4) : Fin 6 := ⟨(shatteredBinaryTriples (W i)).card,hEach i⟩
  have hPos (i : Fin 4) : 1 ≤ (d i).val :=
    Finset.one_le_card.mpr (sixTrace_has_shattered_triple _ (hNE i) (hm i)
      (fun q => hQ i ⟨_,sixQuartetCoords_injective q⟩))
  obtain ⟨e,h₀,h₁,h₂,h₃⟩ := degreeFour_small_reorder d hPos (by exact Nat.le_of_lt_succ hSmall)
  exact degreeFour_three_budget_one_impossible (W ∘ e) (fun i => hNE (e i))
    (fun i => hm (e i)) (fun i => hQ (e i)) (fun i w hw => by
      obtain ⟨j,hj,hjw⟩ := hCover (e i) w hw
      refine ⟨e.symm j,fun he => hj ?_,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hjw⟩
      rw [← he,Equiv.apply_symm_apply])
    (fun _ _ hij => hSep (fun h => hij (e.injective h))) h₀ h₁ h₂ h₃

end LeanPapers.DirectSums.DS

