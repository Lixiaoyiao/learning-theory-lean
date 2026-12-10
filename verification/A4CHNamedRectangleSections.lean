import A4CHNamedReferenceGraph
import A4CHNamedScoreRefinement

/-! Actual horizontal rectangle partitions and the names of their
vertical sections and score cells. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B I : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The actual union of the rectangles in a horizontal partition. -/
def namedRectUnion (A C : I → bSet B) : bSet B :=
  namedIndexedUnion (fun i => bSet.prod (A i) (C i))

theorem namedRectUnion_pair (A C : I → bSet B) (s x : bSet B) :
    (bSet.pair s x ∈ᴮ namedRectUnion A C) =
      ⨆ i : I, (s ∈ᴮ A i) ⊓ (x ∈ᴮ C i) := by
  rw [namedRectUnion,namedIndexedUnion_mem]
  apply iSup_congr
  intro i
  exact le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

theorem namedRect_disjoint_of_left {G : B} {A A' C C' : bSet B}
    (h : G ≤ namedDisjointValue A A') :
    G ≤ namedDisjointValue (bSet.prod A C) (bSet.prod A' C') := by
  apply le_iInf
  intro z
  rw [← deduction]
  let D := G ⊓ ((z ∈ᴮ bSet.prod A C) ⊓ (z ∈ᴮ bSet.prod A' C'))
  have hL : D ≤ z ∈ᴮ bSet.prod A C := inf_le_right.trans inf_le_left
  obtain ⟨s,hs,x,_,he⟩ := bSet.mem_prod_iff₂.mp hL
  have hPair : D ≤ bSet.pair s x ∈ᴮ bSet.prod A' C' := bSet.mem_congr he bSet.bv_refl
    (inf_le_right.trans inf_le_right)
  exact (le_inf (inf_le_left.trans (h.trans (iInf_le _ s)))
    (le_inf hs (bSet.mem_left_of_prod_mem hPair))).trans bv_imp_elim

/-- For a record in one horizontal row, the actual named test section
is the corresponding vertical set, not merely equal in measure. -/
theorem namedRectUnion_section_eq_at {G D : B} {X H s : bSet B}
    (A C : I → bSet B) (i : I)
    (hDG : D ≤ G) (hH : G ≤ H =ᴮ namedRectUnion A C)
    (hDisj : ∀ i j, i ≠ j → G ≤ namedDisjointValue (A i) (A j))
    (hs : D ≤ s ∈ᴮ A i) (hC : D ≤ C i ⊆ᴮ X) :
    D ≤ namedRelationSection X H s =ᴮ C i := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedRelationSection_mem]
  have hAt : D ⊓ (bSet.pair s x ∈ᴮ H) = D ⊓ (bSet.pair s x ∈ᴮ namedRectUnion A C) :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (hDG.trans hH)) inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl
        (bSet.bv_symm (inf_le_left.trans (hDG.trans hH))) inf_le_right))
  rw [← inf_assoc,inf_right_comm D (x ∈ᴮ X),hAt,namedRectUnion_pair,
    inf_iSup_eq',iSup_inf_eq']
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases hji : j = i
    · subst j
      exact le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans (inf_le_right.trans inf_le_right))
    · let E := (D ⊓ ((s ∈ᴮ A j) ⊓ (x ∈ᴮ C j))) ⊓ (x ∈ᴮ X)
      change E ≤ _
      have hED : E ≤ D := inf_le_left.trans inf_le_left
      have hAt := (le_inf (hED.trans (hDG.trans ((hDisj i j (Ne.symm hji)).trans (iInf_le _ s))))
        (le_inf (hED.trans hs) (inf_le_left.trans (inf_le_right.trans inf_le_left)))).trans bv_imp_elim
      exact hAt.trans bot_le
  · apply le_iSup_of_le i
    exact le_inf (le_inf inf_le_left (le_inf (inf_le_left.trans hs) inf_le_right))
      (bSet.mem_of_mem_subset (inf_le_left.trans hC) inf_le_right)

/-- The half-open intervals used by literal score grids give a finite
Boolean cover of the possible values of any actual unit cut. -/
def namedHalfOpenCutMesh (m j : ℕ) (C : bSet B) : B :=
  (checkedCut (cutMeshValue m j) ⊆ᴮ C) ⊓ (checkedCut (cutMeshValue m (j+1)) ⊆ᴮ C)ᶜ

theorem namedHalfOpenCutMesh_cover {G : B} (m : ℕ) (hm : 0 < m) (C : bSet B)
    (hLo : G ≤ checkedCut 0 ⊆ᴮ C) (hHi : G ≤ C ⊆ᴮ checkedCut 1) :
    G ≤ ⨆ j : Fin (m+1), namedHalfOpenCutMesh m j.val C := by
  let w (j : ℕ) := (checkedCut (cutMeshValue m j) ⊆ᴮ C)
  have h0 : G ≤ w 0 := by
    unfold w cutMeshValue
    simpa only [Nat.cast_zero,zero_div] using hLo
  have hN : G ≤ (w (m+1))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
    have he : ¬ cutMeshValue m (m+1) ≤ 1 := by
      unfold cutMeshValue
      rw [not_le,lt_div_iff₀ hmQ,one_mul,Nat.cast_add,Nat.cast_one]
      exact lt_add_one _
    exact (bSet.subset_trans' (inf_le_right : G ⊓ w (m+1) ≤ w (m+1))
      (inf_le_left.trans hHi)).trans_eq
      ((checkedCut_subset_checked (B := B) (cutMeshValue m (m+1)) 1).trans (if_neg he))
  exact (le_inf h0 hN).trans (finite_boolean_bracket w (m+1))

theorem namedFiniteHalfOpenCutMesh_cover [Fintype I] {G : B} (m : ℕ) (hm : 0 < m) (C : I → bSet B)
    (hLo : ∀ i, G ≤ checkedCut 0 ⊆ᴮ C i) (hHi : ∀ i, G ≤ C i ⊆ᴮ checkedCut 1) :
    G ≤ ⨆ j : I → Fin (m+1), ⨅ i : I, namedHalfOpenCutMesh m (j i).val (C i) := by
  let e := Fintype.equivFin I
  let f (i : Fin (Fintype.card I)) (j : Fin (m+1)) := namedHalfOpenCutMesh m j.val (C (e.symm i))
  have hf : G ≤ ⨅ i : Fin (Fintype.card I), ⨆ j : Fin (m+1), f i j :=
    le_iInf fun i => namedHalfOpenCutMesh_cover m hm (C (e.symm i)) (hLo (e.symm i)) (hHi (e.symm i))
  refine hf.trans ?_
  refine (finite_choice_cover f).trans ?_
  apply iSup_le
  intro j
  apply le_iSup_of_le (j ∘ e)
  apply le_iInf
  intro i
  simpa only [f,Function.comp_apply,Equiv.symm_apply_apply] using
    (iInf_le (fun k => f k (j k)) (e i))

/-- A fixed half-open mesh decision for each vertical cut makes the
actual score mesh cells exactly weighted unions of the horizontal rows. -/
theorem namedRectPartition_meshCell_eq [Fintype I] {G D : B} {S X σ τ H testGraph testNull : bSet B}
    (A C : I → bSet B) (f : NamedUnitTrainingScore G S σ)
    (ν : NamedProbabilityCutReading G X τ testGraph testNull)
    (hDG : D ≤ G) (hσ : G ≤ sigmaFamilyValue S σ)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hCover : G ≤ S ⊆ᴮ namedIndexedUnion A)
    (hDisj : ∀ i j, i ≠ j → G ≤ namedDisjointValue (A i) (A j))
    (hH : G ≤ H =ᴮ namedRectUnion A C) (hFun : G ≤ bSet.is_func testGraph)
    (hRead : ∀ s : bSet B, G ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X H s) (f.value s) ∈ᴮ testGraph)
    (m : ℕ) (hm : 0 < m) (J : I → Fin (m+1))
    (hJ : ∀ i, D ≤ namedHalfOpenCutMesh m (J i).val (ν.mass (C i))) (j : Fin (m+1)) :
    D ≤ f.meshCell m j.val =ᴮ namedIndexedUnion (fun i => if J i = j then A i else ∅) := by
  have hContains (s : bSet B) (i : I) : D ⊓ (s ∈ᴮ A i) ≤ s ∈ᴮ f.meshCell m (J i).val := by
    let L := D ⊓ (s ∈ᴮ A i)
    have hLG : L ≤ G := inf_le_left.trans hDG
    have hs : L ≤ s ∈ᴮ S := bSet.mem_of_mem_subset
      (hLG.trans (sigmaEvent_subset hσ (hA i))) inf_le_right
    have hEq := namedRectUnion_section_eq_at A C i hLG hH hDisj inf_le_right
      (hLG.trans (sigmaEvent_subset ν.finite.sigma (hC i)))
    have hRef : L ≤ bSet.pair (C i) (ν.mass (C i)) ∈ᴮ testGraph :=
      (le_inf hLG (hLG.trans (hC i))).trans (ν.lookup _)
    have hV : L ≤ f.value s =ᴮ ν.mass (C i) :=
      bSet.eq_of_is_func_of_eq (hLG.trans hFun) hEq ((le_inf hLG hs).trans (hRead s)) hRef
    have hlo : L ≤ checkedCut (cutMeshValue m (J i).val) ⊆ᴮ f.value s :=
      bSet.bv_rw'' (bSet.bv_symm hV) (inf_le_left.trans ((hJ i).trans inf_le_left)) bSet.B_ext_subset_right
    have hhi : L ≤ (checkedCut (cutMeshValue m ((J i).val+1)) ⊆ᴮ f.value s)ᶜ :=
      bSet.bv_rw'' (bSet.bv_symm hV) (inf_le_left.trans ((hJ i).trans inf_le_right))
        (bSet.B_ext_neg (h := bSet.B_ext_subset_right))
    exact ((le_inf (le_inf hLG hs) (le_inf hlo hhi)).trans_eq ((f.meshCell_mem_on m (J i).val s).symm)).trans inf_le_right
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro s
    rw [namedIndexedUnion_mem]
    have hs := bSet.mem_of_mem_subset (le_top.trans (f.meshCell_subset m j.val))
      (inf_le_right : D ⊓ (s ∈ᴮ f.meshCell m j.val) ≤ _)
    have hAt := bSet.mem_of_mem_subset (inf_le_left.trans (hDG.trans hCover)) hs
    rw [namedIndexedUnion_mem] at hAt
    refine (le_inf le_rfl hAt).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    by_cases he : J i = j
    · rw [if_pos he]
      exact inf_le_right
    · rw [if_neg he]
      let E := (D ⊓ (s ∈ᴮ f.meshCell m j.val)) ⊓ (s ∈ᴮ A i)
      have hE : E ≤ s ∈ᴮ f.meshCell m (J i).val :=
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hContains s i)
      have hGt : E ≤ G := inf_le_left.trans (inf_le_left.trans hDG)
      have hne : j.val ≠ (J i).val := fun h => he (Fin.ext h.symm)
      have hAbs := (le_inf (hGt.trans ((f.meshCell_disjoint m hm hne).trans (iInf_le _ s)))
        (le_inf (inf_le_left.trans inf_le_right) hE)).trans bv_imp_elim
      exact hAbs.trans bot_le
  · apply namedEvent_subset_of_mem
    intro s
    rw [namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro i
    by_cases he : J i = j
    · rw [if_pos he]
      simpa only [he] using hContains s i
    · rw [if_neg he]
      exact bSet.bot_of_mem_empty inf_le_right |>.trans bot_le

#print axioms namedRectUnion_section_eq_at
#print axioms namedFiniteHalfOpenCutMesh_cover
#print axioms namedRectPartition_meshCell_eq
end A4CH

