import LeanPapers.DirectSums.DSMixedTagGeometry

/-! The full binary two-input example from Section 6. -/

namespace LeanPapers.DirectSums.DS

private theorem repeated_grid_corner :
    ∀ x : Fin 3 → Fin 2 × Fin 2, Function.Injective x →
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ (x i).1 = (x j).1 ∧ (x i).2 = (x k).2 := by
  decide

/-- The full binary class on two inputs has ordinary DS dimension two. -/
theorem full_binary_pair_exact : Exact (Set.univ : Set (Fin 2 → Bool)) 1 2 := by
  refine ⟨hasDim_of_binary_grid (Function.Embedding.refl _) (fun _ => id)
    (fun _ => Function.injective_id) (fun f => ⟨f,Set.mem_univ _,fun _ => rfl⟩),?_⟩
  intro n h
  obtain ⟨x,_,_,_⟩ := h
  simpa using Fintype.card_le_of_injective x x.injective

/-- Dimensions `(2,2)` can give product dimension two, even for the full
binary classes. The repeated row and column of a grid corner prevent a move. -/
theorem full_binary_pair_product_exact :
    Exact (product (Set.univ : Set (Fin 2 → Bool)) (Set.univ : Set (Fin 2 → Bool))) 1 2 := by
  refine ⟨full_binary_pair_exact.1.productLeft 0 (g := fun _ => false) (Set.mem_univ _),?_⟩
  intro n hn
  by_contra! h
  obtain ⟨x,rows,hRows,hFit⟩ := hn.lowerLength (by omega : 3 ≤ n)
  obtain ⟨i,j,k,hij,hik,hxj,hxk⟩ := repeated_grid_corner x x.injective
  obtain ⟨w,hw⟩ := hRows.nonempty
  obtain ⟨v,hv,hne,hOff⟩ := (cube_one_iff.mp hRows).2 w hw i
  apply hne
  apply eq_of_sameOff_of_eq hOff
  have hRep (a : Fin 3 → Bool × Bool) (ha : a ∈ rows) :
      (a i).1 = (a j).1 ∧ (a i).2 = (a k).2 := by
    obtain ⟨_,⟨f,_,g,_,rfl⟩,hf⟩ := hFit a ha
    exact ⟨(congrArg Prod.fst (hf i)).trans ((congrArg f hxj).trans (congrArg Prod.fst (hf j)).symm),
      (congrArg Prod.snd (hf i)).trans ((congrArg g hxk).trans (congrArg Prod.snd (hf k)).symm)⟩
  exact Prod.ext ((hRep v hv).1.trans ((congrArg Prod.fst (hOff j hij.symm)).trans (hRep w hw).1.symm))
    ((hRep v hv).2.trans ((congrArg Prod.snd (hOff k hik.symm)).trans (hRep w hw).2.symm))

end LeanPapers.DirectSums.DS
