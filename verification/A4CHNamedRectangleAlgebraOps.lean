import A4CHNamedRectangleRefinement
import A4CHNamedMonotoneClassOps

/-! The actual finite-union algebra of named measurable rectangles:
products distribute over intersections and complements are refined along
the finite horizontal membership partition. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B I J : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedRectUnion_productBorel_mem [Fintype I] {G : B} {S X σ τ : bSet B}
    (A C : I → bSet B) (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ) :
    G ≤ namedRectUnion A C ∈ᴮ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ) :=
  namedFiniteUnion_sigma _ (le_top.trans (generatedBorelName_sigmaFamily _ _))
    (fun i => namedProductBorel_rectangle_measurable hσ hτ (hA i) (hC i))

theorem namedRectUnion_reindex (e : I ≃ J) (A C : J → bSet B) :
    (⊤ : B) ≤ namedRectUnion (A ∘ e) (C ∘ e) =ᴮ namedRectUnion A C := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedRectUnion,namedIndexedUnion_mem,top_inf_eq]
  apply le_antisymm
  · exact iSup_le fun i => le_iSup (fun j : J => z ∈ᴮ bSet.prod (A j) (C j)) (e i)
  · apply iSup_le
    intro j
    apply le_iSup_of_le (e.symm j)
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    exact le_rfl

theorem namedRectUnion_empty (A C : Fin 0 → bSet B) :
    (⊤ : B) ≤ namedRectUnion A C =ᴮ (∅ : bSet B) := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedRectUnion,namedIndexedUnion_mem,top_inf_eq]
  exact le_antisymm (iSup_le fun i => Fin.elim0 i) ((bSet.bot_of_mem_empty le_rfl).trans bot_le)

theorem namedRectUnion_singleton (U V : bSet B) :
    (⊤ : B) ≤ namedRectUnion (fun _ : Fin 1 => U) (fun _ : Fin 1 => V) =ᴮ bSet.prod U V := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedRectUnion,namedIndexedUnion_mem,top_inf_eq,iSup_const]

private theorem product_intersection_member (A C U V z : bSet B) :
    ((z ∈ᴮ bSet.prod A C) ⊓ (z ∈ᴮ bSet.prod U V)) =
      (z ∈ᴮ bSet.prod (namedEventIntersection A U) (namedEventIntersection C V)) := by
  apply le_antisymm
  · let D := (z ∈ᴮ bSet.prod A C) ⊓ (z ∈ᴮ bSet.prod U V)
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp (show D ≤ z ∈ᴮ bSet.prod A C from inf_le_left)
    have hPair : D ≤ bSet.pair s x ∈ᴮ bSet.prod U V := bSet.mem_congr he bSet.bv_refl inf_le_right
    have hL : D ≤ s ∈ᴮ namedEventIntersection A U := by
      rw [namedEventIntersection_mem]
      exact le_inf hs (bSet.mem_left_of_prod_mem hPair)
    have hR : D ≤ x ∈ᴮ namedEventIntersection C V := by
      rw [namedEventIntersection_mem]
      exact le_inf hx (bSet.mem_right_of_prod_mem hPair)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (bSet.prod_mem hL hR)
  · let D := z ∈ᴮ bSet.prod (namedEventIntersection A U) (namedEventIntersection C V)
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp (show D ≤ _ from le_rfl)
    rw [namedEventIntersection_mem] at hs hx
    exact le_inf (bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (bSet.prod_mem (hs.trans inf_le_left) (hx.trans inf_le_left)))
      (bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (bSet.prod_mem (hs.trans inf_le_right) (hx.trans inf_le_right)))

theorem namedRectUnion_inter (A C : I → bSet B) (U V : J → bSet B) :
    (⊤ : B) ≤ namedEventIntersection (namedRectUnion A C) (namedRectUnion U V) =ᴮ
      namedRectUnion (fun p : I × J => namedEventIntersection (A p.1) (U p.2))
        (fun p : I × J => namedEventIntersection (C p.1) (V p.2)) := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedEventIntersection_mem,namedRectUnion,namedIndexedUnion_mem,top_inf_eq]
  rw [iSup_inf_eq',iSup_prod]
  apply iSup_congr
  intro i
  rw [inf_iSup_eq']
  exact iSup_congr (fun j => product_intersection_member (A i) (C i) (U j) (V j) z)

private theorem local_complement_eq {D a b : B} (he : D ⊓ a = D ⊓ b) : D ⊓ aᶜ = D ⊓ bᶜ := by
  have h (x : B) : D ⊓ (D ⊓ x)ᶜ = D ⊓ xᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← h a,← h b,he]

private theorem product_pair_mem_eq (S X s x : bSet B) :
    (bSet.pair s x ∈ᴮ bSet.prod S X) = ((s ∈ᴮ S) ⊓ (x ∈ᴮ X)) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

private theorem namedRectUnion_partition_compl [Fintype I] {G : B} {S X σ τ : bSet B}
    (A C : I → bSet B) (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hCover : G ≤ S ⊆ᴮ namedIndexedUnion A)
    (hDisj : ∀ i j, i ≠ j → G ≤ namedDisjointValue (A i) (A j)) :
    G ≤ namedRelativeComplement (bSet.prod S X) (namedRectUnion A C) =ᴮ
      namedRectUnion A (fun i => namedRelativeComplement X (C i)) := by
  let K (i : I) := namedRelativeComplement X (C i)
  let U := namedRelativeComplement (bSet.prod S X) (namedRectUnion A C)
  let V := namedRectUnion A K
  have hS : G ≤ V ⊆ᴮ bSet.prod S X := sigmaEvent_subset (le_top.trans (generatedBorelName_sigmaFamily _ _))
    (namedRectUnion_productBorel_mem A K hσ hτ hA (fun i => namedRelativeComplement_sigma hτ (hC i)))
  have localEq {D : B} (s x : bSet B) (hDG : D ≤ G) (hs : D ≤ s ∈ᴮ S) (hx : D ≤ x ∈ᴮ X) :
      D ⊓ (bSet.pair s x ∈ᴮ U) = D ⊓ (bSet.pair s x ∈ᴮ V) := by
    have hCover' : D ≤ ⨆ i : I, s ∈ᴮ A i := by
      rw [← namedIndexedUnion_mem]
      exact bSet.mem_of_mem_subset (hDG.trans hCover) hs
    have he : D = ⨆ i : I, D ⊓ (s ∈ᴮ A i) := by
      rw [← inf_iSup_eq']
      exact (inf_eq_left.mpr hCover').symm
    rw [he,iSup_inf_eq',iSup_inf_eq']
    apply iSup_congr
    intro i
    let T := D ⊓ (s ∈ᴮ A i)
    have hTG : T ≤ G := inf_le_left.trans hDG
    have hTX : T ≤ x ∈ᴮ X := inf_le_left.trans hx
    have hTS : T ≤ s ∈ᴮ S := inf_le_left.trans hs
    have hSec {P : I → bSet B} (hP : T ≤ P i ⊆ᴮ X) :
        T ⊓ (bSet.pair s x ∈ᴮ namedRectUnion A P) = T ⊓ (x ∈ᴮ P i) := by
      have hEq := namedRectUnion_section_eq_at A P i hTG bSet.bv_refl hDisj inf_le_right hP
      have hAt : T ⊓ (x ∈ᴮ namedRelationSection X (namedRectUnion A P) s) = T ⊓ (x ∈ᴮ P i) :=
        le_antisymm (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hEq) inf_le_right))
          (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hEq)) inf_le_right))
      rw [namedRelationSection_mem,← inf_assoc,inf_eq_left.mpr hTX] at hAt
      exact hAt
    have hReal := hSec (hTG.trans (sigmaEvent_subset hτ (hC i)))
    have hRest := hSec (P := K) bSet.subset.mk_subset
    change T ⊓ (bSet.pair s x ∈ᴮ U) = T ⊓ (bSet.pair s x ∈ᴮ V)
    rw [hRest]
    change T ⊓ (bSet.pair s x ∈ᴮ namedRelativeComplement (bSet.prod S X) (namedRectUnion A C)) =
      T ⊓ (x ∈ᴮ namedRelativeComplement X (C i))
    rw [namedRelativeComplement_mem,namedRelativeComplement_mem,product_pair_mem_eq]
    rw [← inf_assoc,inf_eq_left.mpr (le_inf hTS hTX),← inf_assoc,inf_eq_left.mpr hTX]
    exact local_complement_eq hReal
  have step {L R : bSet B} (hL : G ≤ L ⊆ᴮ bSet.prod S X)
      (he : ∀ (s x : bSet B) {D : B}, D ≤ G → D ≤ s ∈ᴮ S → D ≤ x ∈ᴮ X →
        D ⊓ (bSet.pair s x ∈ᴮ L) = D ⊓ (bSet.pair s x ∈ᴮ R)) : G ≤ L ⊆ᴮ R := by
    apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ L)
    have hD : D ≤ z ∈ᴮ bSet.prod S X := bSet.mem_of_mem_subset (inf_le_left.trans hL) inf_le_right
    obtain ⟨s,hs,x,hx,heq⟩ := bSet.mem_prod_iff₂.mp hD
    have hp : D ≤ bSet.pair s x ∈ᴮ L := bSet.mem_congr heq bSet.bv_refl inf_le_right
    exact bSet.mem_congr (bSet.bv_symm heq) bSet.bv_refl
      (((le_inf le_rfl hp).trans_eq (he s x inf_le_left hs hx)).trans inf_le_right)
  exact bSet.subset_ext (step bSet.subset.mk_subset (fun s x {_} hD hs hx => localEq s x hD hs hx))
    (step hS (fun s x {_} hD hs hx => (localEq s x hD hs hx).symm))

theorem namedRectUnion_complement_refined [Fintype I] {G : B} {S X σ τ : bSet B}
    (A C : I → bSet B) (hσ : G ≤ sigmaFamilyValue S σ) (hτ : G ≤ sigmaFamilyValue X τ)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ) :
    G ≤ namedRelativeComplement (bSet.prod S X) (namedRectUnion A C) =ᴮ
      namedRectUnion (namedFiniteBooleanCell S A) (fun p => namedRelativeComplement X (namedRectMaskColumn C p)) := by
  have he := namedRectUnion_mask_refinement A C (fun i => sigmaEvent_subset hσ (hA i))
    (fun i => sigmaEvent_subset hτ (hC i))
  have hCover : G ≤ S ⊆ᴮ namedIndexedUnion (namedFiniteBooleanCell S A) := by
    apply namedEvent_subset_of_mem
    intro s
    rw [namedIndexedUnion_mem,← namedFiniteBooleanCell_cover S A s]
    exact inf_le_right
  exact bSet.bv_trans (namedComplement_congr he)
    (namedRectUnion_partition_compl _ _ hσ hτ (fun p => namedFiniteBooleanCell_sigma A p hσ hA)
      (fun p => namedRectMaskColumn_sigma C p hτ hC) hCover
      (fun _ _ h => le_top.trans (namedFiniteBooleanCell_disjoint S A h)))

#print axioms namedRectUnion_inter
#print axioms namedRectUnion_complement_refined
end A4CH

