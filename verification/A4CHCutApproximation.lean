import A4CHAdditiveCutCompactness
import A4BooleanGridArithmetic
import A4CHAtomicProbability

/-! Finite local rational approximations to a finite matrix of internal
Dedekind reals. The approximation does not represent those reals by
ground-model reals and does not require an atomic forcing algebra. -/

open Lattice A4BooleanReal
open scoped Flypitch bSet Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem checked_below_of_tag {Γ : B} {x : bSet B}
    (h : Γ ≤ x ∈ᴮ roundedCutCarrier B) (q : ℚ) :
    Γ ⊓ (rationalTag q ∈ᴮ x) ≤ checkedCut q ⊆ᴮ x := by
  apply cutSubset_of_checked (C := checkedCut q) (le_top.trans (cutName_subset _))
  intro r
  rw [checkedCut_mem]
  by_cases hr : r < q
  · rw [if_pos hr,inf_top_eq]
    exact cut_down h hr
  · rw [if_neg hr,inf_bot_eq]
    exact bot_le

/-- At each rational threshold an internal real is on one of the two
non-strict sides, with both allowed at equality. -/
theorem cut_upper_on_not_lower {Γ : B} {x : bSet B}
    (h : Γ ≤ x ∈ᴮ roundedCutCarrier B) (q : ℚ) :
    Γ ⊓ (checkedCut q ⊆ᴮ x)ᶜ ≤ x ⊆ᴮ checkedCut q := by
  let Δ := Γ ⊓ (checkedCut q ⊆ᴮ x)ᶜ
  have hTyped := h.trans_eq (roundedCutCarrier_mem x)
  apply cutSubset_of_checked (C := x) (inf_le_left.trans
    (hTyped.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))))
  intro r
  rw [checkedCut_mem]
  by_cases hr : r < q
  · rw [if_pos hr]
    exact le_top
  · rw [if_neg hr]
    let Ξ := Δ ⊓ (rationalTag r ∈ᴮ x)
    have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
    have hrx : Ξ ≤ rationalTag r ∈ᴮ x := inf_le_right
    have hq : Ξ ≤ rationalTag q ∈ᴮ x := by
      rcases eq_or_lt_of_le (le_of_not_gt hr) with he | hl
      · exact he.symm ▸ hrx
      · exact (le_inf hΓ hrx).trans (cut_down h hl)
    exact (le_inf ((le_inf hΓ hq).trans (checked_below_of_tag h q))
      (inf_le_left.trans inf_le_right : Ξ ≤ (checkedCut q ⊆ᴮ x)ᶜ)).trans inf_compl_eq_bot.le

def cutMeshValue (m j : ℕ) : ℚ := (j : ℚ)/m

def cutMeshCell (m j : ℕ) (x : bSet B) : B :=
  (checkedCut (cutMeshValue m j) ⊆ᴮ x) ⊓ (x ⊆ᴮ checkedCut (cutMeshValue m (j+1)))

theorem cutMeshValue_bounds (m : ℕ) (j : Fin (m+1)) (hm : 0 < m) :
    0 ≤ cutMeshValue m j.val ∧ cutMeshValue m j.val ≤ 1 := by
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  refine ⟨by unfold cutMeshValue; positivity,?_⟩
  unfold cutMeshValue
  apply (div_le_iff₀ hmQ).mpr
  rw [one_mul]
  exact_mod_cast Nat.lt_succ_iff.mp j.isLt

theorem cutMeshValue_succ (m j : ℕ) :
    cutMeshValue m (j+1) = cutMeshValue m j + 1/(m : ℚ) := by
  simp [cutMeshValue, Nat.cast_add, add_div]

set_option maxHeartbeats 750000 in
theorem cutMesh_cover {Γ : B} (m : ℕ) (hm : 0 < m) (x : bSet B)
    (hX : Γ ≤ x ∈ᴮ roundedCutCarrier B)
    (hLo : Γ ≤ checkedCut 0 ⊆ᴮ x) (hHi : Γ ≤ x ⊆ᴮ checkedCut 1) :
    Γ ≤ ⨆ j : Fin (m+1), cutMeshCell m j.val x := by
  let w (j : ℕ) := (checkedCut (cutMeshValue m j) ⊆ᴮ x)
  have h0 : Γ ≤ w 0 := by
    change Γ ≤ checkedCut (cutMeshValue m 0) ⊆ᴮ x
    have he : cutMeshValue m 0 = 0 := by simp [cutMeshValue]
    rw [he]
    exact hLo
  have hN : Γ ≤ (w (m+1))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
    have he : ¬ cutMeshValue m (m+1) ≤ 1 := by
      unfold cutMeshValue
      rw [not_le,lt_div_iff₀ hmQ,one_mul,Nat.cast_add,Nat.cast_one]
      exact lt_add_one _
    exact (bSet.subset_trans' (inf_le_right : Γ ⊓ w (m+1) ≤ w (m+1)) (inf_le_left.trans hHi)).trans_eq
      ((checkedCut_subset_checked (B := B) (cutMeshValue m (m+1)) 1).trans (if_neg he))
  refine (le_inf le_rfl (le_inf h0 hN)).trans ?_
  refine (inf_le_inf_left Γ (finite_boolean_bracket w (m+1))).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  apply le_iSup_of_le j
  exact le_inf (inf_le_right.trans inf_le_left)
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
      (cut_upper_on_not_lower hX (cutMeshValue m (j.val+1))))

theorem finite_cutMesh_cover {I : Type} [Fintype I] {Γ : B} (m : ℕ) (hm : 0 < m) (x : I → bSet B)
    (hX : ∀ i, Γ ≤ x i ∈ᴮ roundedCutCarrier B)
    (hLo : ∀ i, Γ ≤ checkedCut 0 ⊆ᴮ x i) (hHi : ∀ i, Γ ≤ x i ⊆ᴮ checkedCut 1) :
    Γ ≤ ⨆ j : I → Fin (m+1), ⨅ i, cutMeshCell m (j i).val (x i) := by
  let e := Fintype.equivFin I
  let f (i : Fin (Fintype.card I)) (j : Fin (m+1)) := cutMeshCell m j.val (x (e.symm i))
  refine (le_iInf (fun i => cutMesh_cover m hm (x (e.symm i)) (hX _) (hLo _) (hHi _))).trans ?_
  refine (finite_choice_cover f).trans ?_
  apply iSup_le
  intro j
  apply le_iSup_of_le (j ∘ e)
  apply le_iInf
  intro i
  simpa only [f,Function.comp_apply,Equiv.symm_apply_apply] using (iInf_le (fun k => f k (j k)) (e i))

#print axioms cut_upper_on_not_lower
#print axioms cutMesh_cover
#print axioms finite_cutMesh_cover

end A4CH
