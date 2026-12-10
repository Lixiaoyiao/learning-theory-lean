import A4CHNamedProductFubini
import A4CHNamedPolicyEvents

/-! Every finite rectangle union admits the actual disjoint horizontal
partition needed by the named grid Fubini proof. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B I : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The vertical column matching a finite horizontal membership mask. -/
def namedRectMaskColumn (C : I → bSet B) (p : I → Bool) : bSet B :=
  namedIndexedUnion (fun i => if p i then C i else ∅)

theorem namedRectMaskColumn_sigma [Fintype I] {G : B} {X τ : bSet B}
    (C : I → bSet B) (p : I → Bool) (hS : G ≤ sigmaFamilyValue X τ)
    (hC : ∀ i, G ≤ C i ∈ᴮ τ) : G ≤ namedRectMaskColumn C p ∈ᴮ τ := by
  apply namedFiniteUnion_sigma _ hS
  intro i
  by_cases hi : p i = true
  · simpa only [hi,if_true] using hC i
  · simpa only [hi,if_false] using (hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)) :
      G ≤ (∅ : bSet B) ∈ᴮ τ)

private theorem namedRectUnion_subset {G : B} {S X : bSet B} (A C : I → bSet B)
    (hA : ∀ i, G ≤ A i ⊆ᴮ S) (hC : ∀ i, G ≤ C i ⊆ᴮ X) :
    G ≤ namedRectUnion A C ⊆ᴮ bSet.prod S X := by
  apply namedEvent_subset_of_mem
  intro z
  rw [namedRectUnion,namedIndexedUnion_mem,inf_iSup_eq']
  apply iSup_le
  intro i
  let D := G ⊓ (z ∈ᴮ bSet.prod (A i) (C i))
  have hD : D ≤ z ∈ᴮ bSet.prod (A i) (C i) := inf_le_right
  obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp hD
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (bSet.prod_mem
    (bSet.mem_of_mem_subset (inf_le_left.trans (hA i)) hs) (bSet.mem_of_mem_subset (inf_le_left.trans (hC i)) hx))

private theorem namedRectUnion_pair_mask_refinement [Fintype I] (S : bSet B) (A C : I → bSet B) (s x : bSet B) :
    (s ∈ᴮ S) ⊓ (bSet.pair s x ∈ᴮ namedRectUnion A C) =
      (bSet.pair s x ∈ᴮ namedRectUnion (namedFiniteBooleanCell S A) (namedRectMaskColumn C)) := by
  rw [namedRectUnion_pair,namedRectUnion_pair,namedFiniteBooleanCell_cover S A s,iSup_inf_eq']
  apply iSup_congr
  intro p
  rw [namedRectMaskColumn,namedIndexedUnion_mem,inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro i
  let E := s ∈ᴮ namedFiniteBooleanCell S A p
  have hE : E ≤ if p i then (s ∈ᴮ A i) else (s ∈ᴮ A i)ᶜ :=
    ((namedFiniteBooleanCell_mem S A p s).le.trans inf_le_right).trans (iInf_le _ i)
  by_cases hi : p i = true
  · simp only [hi,if_true] at hE ⊢
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (le_inf inf_le_left (le_inf (inf_le_left.trans hE) inf_le_right))
  · simp only [hi] at hE ⊢
    have hL : E ⊓ ((s ∈ᴮ A i) ⊓ (x ∈ᴮ C i)) ≤ (⊥ : B) :=
      (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hE)).trans inf_compl_eq_bot.le
    have hR : E ⊓ (x ∈ᴮ (∅ : bSet B)) ≤ (⊥ : B) := bSet.bot_of_mem_empty inf_le_right
    exact (bot_unique hL).trans (bot_unique hR).symm

/-- Actual named union equality, including arbitrary mixed point names.
The refinement replaces arbitrary overlapping rectangles by a disjoint
horizontal partition without changing the event. -/
theorem namedRectUnion_mask_refinement [Fintype I] {G : B} {S X : bSet B} (A C : I → bSet B)
    (hA : ∀ i, G ≤ A i ⊆ᴮ S) (hC : ∀ i, G ≤ C i ⊆ᴮ X) :
    G ≤ namedRectUnion A C =ᴮ namedRectUnion (namedFiniteBooleanCell S A) (namedRectMaskColumn C) := by
  let W := namedRectUnion A C
  let V := namedRectUnion (namedFiniteBooleanCell S A) (namedRectMaskColumn C)
  have hW : G ≤ W ⊆ᴮ bSet.prod S X := namedRectUnion_subset A C hA hC
  have hCol (p : I → Bool) : G ≤ namedRectMaskColumn C p ⊆ᴮ X := by
    apply namedEvent_subset_of_mem
    intro x
    rw [namedRectMaskColumn,namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro i
    by_cases hi : p i = true
    · rw [if_pos hi]
      exact bSet.mem_of_mem_subset (inf_le_left.trans (hC i)) inf_le_right
    · rw [if_neg hi]
      exact (bSet.bot_of_mem_empty inf_le_right).trans bot_le
  have hV : G ≤ V ⊆ᴮ bSet.prod S X :=
    namedRectUnion_subset _ _ (fun _ => bSet.subset.mk_subset) hCol
  have hAt (s x : bSet B) {D : B} (hs : D ≤ s ∈ᴮ S) :
      D ⊓ (bSet.pair s x ∈ᴮ W) = D ⊓ (bSet.pair s x ∈ᴮ V) := by
    have h := namedRectUnion_pair_mask_refinement S A C s x
    calc
      _ = (D ⊓ (s ∈ᴮ S)) ⊓ (bSet.pair s x ∈ᴮ W) := by rw [inf_eq_left.mpr hs]
      _ = _ := by rw [inf_assoc,h]
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ W)
    have ht : D ≤ z ∈ᴮ bSet.prod S X := bSet.mem_of_mem_subset (inf_le_left.trans hW) inf_le_right
    obtain ⟨s,hs,x,_,he⟩ := bSet.mem_prod_iff₂.mp ht
    have hE : D ≤ bSet.pair s x ∈ᴮ W := bSet.mem_congr he bSet.bv_refl inf_le_right
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl ((le_inf le_rfl hE).trans_eq (hAt s x hs) |>.trans inf_le_right)
  · apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ V)
    have ht : D ≤ z ∈ᴮ bSet.prod S X := bSet.mem_of_mem_subset (inf_le_left.trans hV) inf_le_right
    obtain ⟨s,hs,x,_,he⟩ := bSet.mem_prod_iff₂.mp ht
    have hE : D ≤ bSet.pair s x ∈ᴮ V := bSet.mem_congr he bSet.bv_refl inf_le_right
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl ((le_inf le_rfl hE).trans_eq ((hAt s x hs).symm) |>.trans inf_le_right)

/-- The actual lower and upper literal grids bracket the joint mass for
every finite, possibly overlapping union of named measurable rectangles. -/
theorem namedFiniteRectUnion_grid_fubini {G : B} [Fintype I]
    {S X σ τ ξ H testGraph testNull : bSet B} {train joint : bSet B → bSet B}
    (μ : NamedFiniteCutLaw G S σ train)
    (ν : NamedProbabilityCutReading G X τ testGraph testNull)
    (ρ : NamedFiniteCutLaw G (bSet.prod S X) ξ joint)
    (hRect : NamedRectangleProductLaw G σ τ train ν.mass joint)
    (hRectMeas : ∀ U V, (G ⊓ (U ∈ᴮ σ)) ⊓ (V ∈ᴮ τ) ≤ bSet.prod U V ∈ᴮ ξ)
    (A C : I → bSet B) (f : NamedUnitTrainingScore G S σ)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hH : G ≤ H =ᴮ namedRectUnion A C) (hFun : G ≤ bSet.is_func testGraph)
    (hRead : ∀ s : bSet B, G ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X H s) (f.value s) ∈ᴮ testGraph)
    (m : ℕ) (hm : 0 < m) :
    G ≤ (namedScoreGridSum f train m (fun j => cutMeshValue m j.val) ⊆ᴮ joint H) ⊓
      (joint H ⊆ᴮ namedScoreGridSum f train m (fun j => cutMeshValue m (j.val+1))) := by
  let P := namedFiniteBooleanCell S A
  let Q := namedRectMaskColumn C
  have hP (p : I → Bool) : G ≤ P p ∈ᴮ σ := namedFiniteBooleanCell_sigma A p μ.sigma hA
  have hQ (p : I → Bool) : G ≤ Q p ∈ᴮ τ := namedRectMaskColumn_sigma C p ν.finite.sigma hC
  have hCover : G ≤ S ⊆ᴮ namedIndexedUnion P := by
    apply namedEvent_subset_of_mem
    intro s
    rw [namedIndexedUnion_mem,← namedFiniteBooleanCell_cover S A s]
    exact inf_le_right
  have he := namedRectUnion_mask_refinement A C (fun i => sigmaEvent_subset μ.sigma (hA i))
    (fun i => sigmaEvent_subset ν.finite.sigma (hC i))
  exact namedRectPartition_grid_fubini μ ν ρ hRect P Q f hP hQ
    (fun p => (le_inf (le_inf le_rfl (hP p)) (hQ p)).trans (hRectMeas _ _))
    hCover (fun _ _ h => le_top.trans (namedFiniteBooleanCell_disjoint S A h))
    (bSet.bv_trans hH he) hFun hRead m hm

#print axioms namedRectUnion_mask_refinement
#print axioms namedFiniteRectUnion_grid_fubini
end A4CH

