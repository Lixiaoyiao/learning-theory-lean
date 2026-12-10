import A4CHNamedCutProduct
import A4CHNamedRectangleSections

/-! Finite-grid Fubini for actual finite rectangle partitions. The
section mass is read from the real probability graph and the only
product-law premise is the exact rectangle formula. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B I : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The literal product formula on measurable rectangles, with both
marginal masses and the joint mass actual names. -/
def NamedRectangleProductLaw (G : B) (σ τ : bSet B)
    (train test joint : bSet B → bSet B) : Prop :=
  ∀ U V : bSet B, (G ⊓ (U ∈ᴮ σ)) ⊓ (V ∈ᴮ τ) ≤
    joint (bSet.prod U V) =ᴮ nonnegativeMulCut (train U) (test V)

private theorem scaledWeightedSum {D : B} [Fintype I] (w : I → ℚ) (P : I → bSet B)
    (hP : ∀ i, D ≤ P i ∈ᴮ roundedCutCarrier B) :
    D ≤ finiteWeightedCut (fun _ : I => 1) (fun i => scaleCut (w i) (P i)) =ᴮ finiteWeightedCut w P :=
  finiteCutSum_congr _ _ _ (fun _ => scaleCut_one (scaleCut_typed _ (hP _)))

/-- Exact lower and upper literal mesh inequalities for a measurable
event obtained by combining disjoint training rows with measurable
test columns. No simple-integral or Fubini inequality is an input. -/
theorem namedRectPartition_grid_fubini {G : B} [Fintype I]
    {S X σ τ ξ H testGraph testNull : bSet B}
    {train joint : bSet B → bSet B}
    (μ : NamedFiniteCutLaw G S σ train)
    (ν : NamedProbabilityCutReading G X τ testGraph testNull)
    (ρ : NamedFiniteCutLaw G (bSet.prod S X) ξ joint)
    (hRect : NamedRectangleProductLaw G σ τ train ν.mass joint)
    (A C : I → bSet B) (f : NamedUnitTrainingScore G S σ)
    (hA : ∀ i, G ≤ A i ∈ᴮ σ) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hR : ∀ i, G ≤ bSet.prod (A i) (C i) ∈ᴮ ξ)
    (hCover : G ≤ S ⊆ᴮ namedIndexedUnion A)
    (hDisj : ∀ i j, i ≠ j → G ≤ namedDisjointValue (A i) (A j))
    (hH : G ≤ H =ᴮ namedRectUnion A C)
    (hFun : G ≤ bSet.is_func testGraph)
    (hRead : ∀ s : bSet B, G ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X H s) (f.value s) ∈ᴮ testGraph)
    (m : ℕ) (hm : 0 < m) :
    G ≤ (namedScoreGridSum f train m (fun j => cutMeshValue m j.val) ⊆ᴮ joint H) ⊓
      (joint H ⊆ᴮ namedScoreGridSum f train m (fun j => cutMeshValue m (j.val+1))) := by
  let P (i : I) := train (A i)
  let V (i : I) := ν.mass (C i)
  let M (i : I) := joint (bSet.prod (A i) (C i))
  have hP (i : I) : G ≤ P i ∈ᴮ roundedCutCarrier B := (le_inf le_rfl (hA i)).trans (μ.typed _)
  have hP₀ (i : I) : G ≤ checkedCut 0 ⊆ᴮ P i := (le_inf le_rfl (hA i)).trans (μ.nonnegative _)
  have hV₀ (i : I) : G ≤ checkedCut 0 ⊆ᴮ V i := (le_inf le_rfl (hC i)).trans (ν.finite.nonnegative _)
  have hV₁ (i : I) : G ≤ V i ⊆ᴮ checkedCut 1 := (le_inf le_rfl (hC i)).trans (ν.finite.bounded _)
  have hV (i : I) : G ≤ V i ∈ᴮ roundedCutCarrier B := (le_inf le_rfl (hC i)).trans (ν.finite.typed _)
  have hProd (i : I) : G ≤ M i =ᴮ nonnegativeMulCut (P i) (V i) :=
    (le_inf (le_inf le_rfl (hA i)) (hC i)).trans (hRect _ _)
  have hJoint : G ≤ joint H =ᴮ finiteWeightedCut (fun _ : I => 1) M := by
    have hE := (le_inf le_rfl hH).trans (ρ.congr _ _)
    have hU := namedFiniteCutLaw_union_mask ρ (fun i => bSet.prod (A i) (C i)) (fun _ => true) hR
      (fun i j hij => namedRect_disjoint_of_left (hDisj i j hij))
    exact bSet.bv_trans hE (by simpa only [namedRectUnion,if_true,M] using hU)
  have hMesh := namedFiniteHalfOpenCutMesh_cover m hm V hV₀ hV₁
  refine (le_inf le_rfl hMesh).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro J
  let D := G ⊓ ⨅ i : I, namedHalfOpenCutMesh m (J i).val (V i)
  have hDG : D ≤ G := inf_le_left
  have hJ (i : I) : D ≤ namedHalfOpenCutMesh m (J i).val (V i) := inf_le_right.trans (iInf_le _ i)
  have hGrid (w : Fin (m+1) → ℚ) (hw : ∀ j, 0 ≤ w j) :
      D ≤ namedScoreGridSum f train m w =ᴮ finiteWeightedCut (fun i => w (J i)) P := by
    let W (j : Fin (m+1)) (i : I) : ℚ := if J i = j then 1 else 0
    have hCell (j : Fin (m+1)) :
        D ≤ train (f.meshCell m j.val) =ᴮ finiteWeightedCut (W j) P := by
      have he := namedRectPartition_meshCell_eq A C f ν hDG μ.sigma hA hC hCover hDisj hH hFun hRead m hm J hJ j
      have ha := namedFiniteCutLaw_union_mask (μ.on hDG) A (fun i => decide (J i = j))
        (fun i => hDG.trans (hA i)) (fun i k hik => hDG.trans (hDisj i k hik))
      exact bSet.bv_trans ((le_inf hDG he).trans (μ.congr _ _)) (by simpa only [W,P,decide_eq_true_eq] using ha)
    have hWeight (i : I) : (∑ j, w j * W j i) = w (J i) := by
      rw [Finset.sum_eq_single (J i)]
      · simp [W]
      · intro j _ hn
        simp [W,Ne.symm hn]
      · simp
    refine bSet.bv_trans (finiteWeightedCut_congr w _ _ hCell) ?_
    have hC := finiteWeightedCut_compose w W P hw (fun _ _ => by unfold W; split_ifs <;> norm_num)
      (fun i => hDG.trans (hP i))
    exact hC.trans_eq (by congr 2; funext i; exact hWeight i)
  let low (j : Fin (m+1)) := cutMeshValue m j.val
  let up (j : Fin (m+1)) := cutMeshValue m (j.val+1)
  have hLow (j : Fin (m+1)) : 0 ≤ low j := (cutMeshValue_bounds m j hm).1
  have hUp (j : Fin (m+1)) : 0 ≤ up j := by unfold up cutMeshValue; positivity
  have hProw (i : I) : (D ≤ scaleCut (low (J i)) (P i) ⊆ᴮ M i) ∧
      (D ≤ M i ⊆ᴮ scaleCut (up (J i)) (P i)) := by
    have hu : D ≤ V i ⊆ᴮ checkedCut (up (J i)) :=
      (le_inf hDG ((hJ i).trans inf_le_right)).trans (cut_upper_on_not_lower (hV i) (up (J i)))
    have hh := nonnegativeMulCut_squeeze_second (hLow (J i)) (hUp (J i)) (hDG.trans (hP i)) (hDG.trans (hP₀ i))
      ((hJ i).trans inf_le_left) hu
    refine ⟨bSet.bv_rw'' (bSet.bv_symm (hDG.trans (hProd i))) hh.1 bSet.B_ext_subset_right,?_⟩
    exact bSet.bv_rw'' (ϕ := fun Q => Q ⊆ᴮ scaleCut (up (J i)) (P i))
      (bSet.bv_symm (hDG.trans (hProd i))) hh.2 bSet.B_ext_subset_left
  let T := finiteWeightedCut (fun _ : I => 1) M
  let LS := finiteWeightedCut (fun _ : I => 1) (fun i => scaleCut (low (J i)) (P i))
  let US := finiteWeightedCut (fun _ : I => 1) (fun i => scaleCut (up (J i)) (P i))
  have hLS : D ≤ LS ⊆ᴮ T := finiteWeightedCut_mono _ _ _ (fun i => (hProw i).1)
  have hUS : D ≤ T ⊆ᴮ US := finiteWeightedCut_mono _ _ _ (fun i => (hProw i).2)
  have hLE : D ≤ LS =ᴮ namedScoreGridSum f train m low :=
    bSet.bv_trans (scaledWeightedSum (fun i => low (J i)) P (fun i => hDG.trans (hP i))) (bSet.bv_symm (hGrid low hLow))
  have hUE : D ≤ US =ᴮ namedScoreGridSum f train m up :=
    bSet.bv_trans (scaledWeightedSum (fun i => up (J i)) P (fun i => hDG.trans (hP i))) (bSet.bv_symm (hGrid up hUp))
  have hJE : D ≤ T =ᴮ joint H := bSet.bv_symm (hDG.trans hJoint)
  exact le_inf
    (bSet.bv_rw'' hJE (bSet.bv_rw'' (ϕ := fun U => U ⊆ᴮ T) hLE hLS bSet.B_ext_subset_left) bSet.B_ext_subset_right)
    (bSet.bv_rw'' hUE (bSet.bv_rw'' (ϕ := fun U => U ⊆ᴮ US) hJE hUS bSet.B_ext_subset_left) bSet.B_ext_subset_right)

#print axioms namedRectPartition_grid_fubini
end A4CH

