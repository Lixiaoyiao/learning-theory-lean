import A4CHNamedTrainingGraphTransport

/-! The recoding inverse image preserves the actual named event operations. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedTrainingArrayPullback_exists_lookup (n : ℕ) (X w : bSet B) :
    ∃ v : Fin n → bSet B,
      ((w ∈ᴮ namedIidCarrier n X) ≤ namedTrainingArrayGraph v ∈ᴮ namedIidTrainingTuple X n) ∧
      ∀ P : bSet B, (w ∈ᴮ namedTrainingArrayPullback n X P) =
        (w ∈ᴮ namedIidCarrier n X) ⊓ (namedTrainingArrayGraph v ∈ᴮ P) := by
  let D := w ∈ᴮ namedIidCarrier n X
  obtain ⟨v,hv,he⟩ := namedIidCylinder_exists_tuple n (fun _ => X) w (show D ≤ _ from le_rfl)
  refine ⟨v,namedTrainingArrayGraph_typed v hv,fun P => ?_⟩
  let E := namedTrainingArrayPullback n X P
  have hz : D ≤ atomicTupleName n v ∈ᴮ namedIidCarrier n X :=
    bSet.mem_congr he bSet.bv_refl le_rfl
  have hl : (w ∈ᴮ E) ≤ D := by
    rw [namedTrainingArrayPullback_mem]
    exact inf_le_left
  change (w ∈ᴮ E) = _
  apply le_antisymm
  · have h := bSet.mem_congr (hl.trans he) bSet.bv_refl (show (w ∈ᴮ E) ≤ w ∈ᴮ E from le_rfl)
    exact le_inf hl ((h.trans_eq (namedTrainingArrayPullback_mem_tuple n X P v)).trans inf_le_right)
  · apply bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he)) bSet.bv_refl
    rw [namedTrainingArrayPullback_mem_tuple]
    exact le_inf (inf_le_left.trans hz) inf_le_right

theorem namedTrainingArrayPullback_congr {D : B} (n : ℕ) (X : bSet B) {P Q : bSet B}
    (he : D ≤ P =ᴮ Q) : D ≤ namedTrainingArrayPullback n X P =ᴮ namedTrainingArrayPullback n X Q := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨v,_,hv⟩ := namedTrainingArrayPullback_exists_lookup n X w
  rw [hv,hv]
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans he)) (inf_le_right.trans inf_le_right)))

theorem namedTrainingArrayPullback_ambient (n : ℕ) (X : bSet B) :
    (⊤ : B) ≤ namedTrainingArrayPullback n X (namedIidTrainingTuple X n) =ᴮ namedIidCarrier n X := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨v,ht,hv⟩ := namedTrainingArrayPullback_exists_lookup n X w
  rw [hv,inf_eq_left.mpr ht]

theorem namedTrainingArrayPullback_empty (n : ℕ) (X : bSet B) :
    (⊤ : B) ≤ namedTrainingArrayPullback n X ∅ =ᴮ (∅ : bSet B) := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨v,_,hv⟩ := namedTrainingArrayPullback_exists_lookup n X w
  have hm (x : bSet B) : (x ∈ᴮ (∅ : bSet B)) = (⊥ : B) :=
    le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  rw [hv,hm (namedTrainingArrayGraph v),hm w,inf_bot_eq]

theorem namedTrainingArrayPullback_relativeComplement (n : ℕ) (X P : bSet B) :
    (⊤ : B) ≤ namedTrainingArrayPullback n X (namedRelativeComplement (namedIidTrainingTuple X n) P) =ᴮ
      namedRelativeComplement (namedIidCarrier n X) (namedTrainingArrayPullback n X P) := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨v,ht,hv⟩ := namedTrainingArrayPullback_exists_lookup n X w
  simp only [top_inf_eq,hv,namedRelativeComplement_mem]
  rw [← inf_assoc,inf_eq_left.mpr ht,compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]

theorem namedTrainingArrayPullback_union₂ (n : ℕ) (X P Q : bSet B) :
    (⊤ : B) ≤ namedTrainingArrayPullback n X (namedUnion₂ P Q) =ᴮ
      namedUnion₂ (namedTrainingArrayPullback n X P) (namedTrainingArrayPullback n X Q) := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨v,_,hv⟩ := namedTrainingArrayPullback_exists_lookup n X w
  simp only [top_inf_eq,namedUnion₂_mem,hv,inf_sup_left]

theorem namedTrainingArrayPullback_indexedUnion {I : Type} (n : ℕ) (X : bSet B) (E : I → bSet B) :
    (⊤ : B) ≤ namedTrainingArrayPullback n X (namedIndexedUnion E) =ᴮ
      namedIndexedUnion (fun i => namedTrainingArrayPullback n X (E i)) := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨v,_,hv⟩ := namedTrainingArrayPullback_exists_lookup n X w
  simp only [top_inf_eq,hv,namedIndexedUnion_mem]
  rw [inf_iSup_eq']

theorem namedTrainingArrayPullback_disjoint {D : B} (n : ℕ) (X : bSet B) {P Q : bSet B}
    (hd : D ≤ namedDisjointValue P Q) :
    D ≤ namedDisjointValue (namedTrainingArrayPullback n X P) (namedTrainingArrayPullback n X Q) := by
  apply le_iInf
  intro w
  obtain ⟨v,_,hv⟩ := namedTrainingArrayPullback_exists_lookup n X w
  rw [← deduction,hv,hv]
  exact (le_inf (inf_le_left.trans (hd.trans (iInf_le _ (namedTrainingArrayGraph v))))
    (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans bv_imp_elim

theorem namedTrainingArrayPullback_mono {D : B} (n : ℕ) (X : bSet B) {P Q : bSet B}
    (h : D ≤ P ⊆ᴮ Q) :
    D ≤ namedTrainingArrayPullback n X P ⊆ᴮ namedTrainingArrayPullback n X Q := by
  apply namedEvent_subset_of_mem
  intro w
  obtain ⟨v,_,hv⟩ := namedTrainingArrayPullback_exists_lookup n X w
  rw [hv,hv]
  exact le_inf (inf_le_right.trans inf_le_left) (bSet.mem_of_mem_subset (inf_le_left.trans h)
    (inf_le_right.trans inf_le_right))

#print axioms namedTrainingArrayPullback_relativeComplement
#print axioms namedTrainingArrayPullback_indexedUnion
end A4CH
