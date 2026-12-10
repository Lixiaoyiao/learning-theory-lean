import LeanPapers.DirectSums.DSSixTraceBounds

/-! Integrate the finite checks with the six-bit projections of the mixed-tag traces. -/

namespace LeanPapers.DirectSums.DS

theorem sixProjectionNotFull_of_twoTag {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool)))
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3)
    (W : Finset (Fin 6 → Bool)) (hW : ∀ w ∈ W, ∃ p, (p,w) ∈ V)
    (e : Fin 4 ↪ Fin 6) : ¬sixProjectionFull W e := by
  intro hf
  let coords : Fin 4 ↪ Fin 6 ⊕ Bool := ⟨Sum.inl ∘ e,Sum.inl_injective.comp e.injective⟩
  have hg : HasDim (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 4 := by
    apply hasDim_of_binary_grid coords (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
    intro p
    obtain ⟨w,hw,ha⟩ := hf p
    obtain ⟨t,ht⟩ := hW w hw
    exact ⟨twoTagRow (t,w), ⟨(t,w),ht,rfl⟩, fun i => congrArg Sum.inl (ha i)⟩
  exact (by decide : ¬(4:ℕ) ≤ 3) (hDS 4 hg)

theorem twoTagSlice_tight_and_owns_triple {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool))) (p : A × B)
    (hNE : (twoTagSlice V p).Nonempty)
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3)
    (hAct : ∀ t w, (t,w) ∈ V → 5 ≤ (activeDirections (twoTagWordTrace V) (twoTagRow (t,w))).card) :
    (∃ w ∈ twoTagSlice V p, (activeDirections (twoTagSlice V p) w).card = 3) ∧
      (shatteredBinaryTriples (twoTagSlice V p)).Nonempty := by
  classical
  have hQ q : ¬sixProjectionFull (twoTagSlice V p) (sixQuartetCoords q) :=
    sixProjectionNotFull_of_twoTag V hDS (twoTagSlice V p)
      (fun w hw => ⟨p,mem_twoTagSlice.mp hw⟩) ⟨_,sixQuartetCoords_injective q⟩
  have hm (w : Fin 6 → Bool) (hw : w ∈ twoTagSlice V p) :
      3 ≤ (activeDirections (twoTagSlice V p) w).card :=
    twoTagSlice_three_binary_moves V hw (hAct p w (mem_twoTagSlice.mp hw))
  obtain ⟨w,hw,hK⟩ := sixTrace_exists_activity_le_three _ hNE hQ
  exact ⟨⟨w,hw,Nat.le_antisymm hK (hm w hw)⟩,sixTrace_has_shattered_triple _ hNE hm hQ⟩

end LeanPapers.DirectSums.DS
