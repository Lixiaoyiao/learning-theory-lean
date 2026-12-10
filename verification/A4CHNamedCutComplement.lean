import A4CHNamedScoreSup

/-! Exact rational strict sublevels of a complementary named cut. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem cut_le_checked_of_excluded_tag {G : B} {M : bSet B} (d : ℚ)
    (hM : G ≤ M ∈ᴮ roundedCutCarrier B) :
    G ⊓ (rationalTag d ∈ᴮ M)ᶜ ≤ M ⊆ᴮ checkedCut d := by
  let D := G ⊓ (rationalTag d ∈ᴮ M)ᶜ
  apply cutSubset_of_checked (roundedCut_subset (inf_le_left.trans hM : D ≤ M ∈ᴮ roundedCutCarrier B))
  intro q
  rw [checkedCut_mem]
  by_cases hq : q < d
  · rw [if_pos hq]
    exact le_top
  rw [if_neg hq]
  have hAt : D ⊓ (rationalTag q ∈ᴮ M) ≤ rationalTag d ∈ᴮ M := by
    rcases (le_of_not_gt hq).eq_or_lt with he | hlt
    · rw [he]
      exact inf_le_right
    · exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (cut_down hM hlt)
  exact (le_inf hAt (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le

set_option maxHeartbeats 1400000 in
/-- If two actual named rounded cuts sum to one, testing a strict
upper threshold of one is exactly testing the corresponding strict lower
threshold of the other. -/
theorem namedCut_complement_strictSublevel {G : B} {C D : bSet B} (q : ℚ)
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (hD : G ≤ D ∈ᴮ roundedCutCarrier B)
    (hSum : G ≤ addCut C D =ᴮ checkedCut 1) :
    G ⊓ (checkedCut q ⊆ᴮ D)ᶜ = G ⊓ (rationalTag (1-q) ∈ᴮ C) := by
  let p : ℚ := 1-q
  change G ⊓ (checkedCut q ⊆ᴮ D)ᶜ = G ⊓ (rationalTag p ∈ᴮ C)
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [checkedCut_subset_name,compl_iInf,inf_iSup_eq']
    apply iSup_le
    intro b
    rw [← compl_compl (rationalTag p ∈ᴮ C),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    let Δ := (G ⊓ (rationalTag b.val ∈ᴮ D)ᶜ) ⊓ (rationalTag p ∈ᴮ C)ᶜ
    have hDb : Δ ≤ D ⊆ᴮ checkedCut b.val := inf_le_left.trans (cut_le_checked_of_excluded_tag b.val hD)
    have hCp : Δ ≤ C ⊆ᴮ checkedCut p :=
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (cut_le_checked_of_excluded_tag p hC)
    have hAdd : Δ ≤ addCut C D ⊆ᴮ addCut (checkedCut p) (checkedCut b.val) := addCut_subset_mono hCp hDb
    have hA : Δ ≤ checkedCut 1 ⊆ᴮ addCut (checkedCut p) (checkedCut b.val) :=
      bSet.bv_rw'' (inf_le_left.trans (inf_le_left.trans hSum)) hAdd bSet.B_ext_subset_left
    have hB : Δ ≤ checkedCut 1 ⊆ᴮ checkedCut (p+b.val) :=
      bSet.bv_rw'' (le_top.trans (addCut_checked p b.val)) hA bSet.B_ext_subset_right
    have hLt : p+b.val < 1 := by unfold p; linarith [b.property]
    rw [checkedCut_subset_checked,if_neg (not_le_of_gt hLt)] at hB
    exact hB
  · apply le_inf inf_le_left
    rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    let Δ := (G ⊓ (rationalTag p ∈ᴮ C)) ⊓ (checkedCut q ⊆ᴮ D)
    have hG : Δ ≤ G := inf_le_left.trans inf_le_left
    have hRounded := hC.trans_eq (roundedCutCarrier_mem C)
    have hUp : Δ ≤ ⨆ a : {a : ℚ // p < a}, rationalTag a.val ∈ᴮ C :=
      inf_le_left.trans (deduction.mpr (hRounded.trans (inf_le_right.trans (iInf_le _ p))))
    refine (le_inf le_rfl hUp).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro a
    have hBelow : 1-a.val < q := by unfold p at a; linarith [a.property]
    obtain ⟨b,hab,hbq⟩ := exists_between hBelow
    let Ξ := Δ ⊓ (rationalTag a.val ∈ᴮ C)
    have hDq : Ξ ≤ checkedCut q ⊆ᴮ D := inf_le_left.trans inf_le_right
    have hTag : Ξ ≤ rationalTag b ∈ᴮ D :=
      hDq.trans_eq (checkedCut_subset_name q D) |>.trans (iInf_le _ (⟨b,hbq⟩ : {b : ℚ // b < q}))
    have hAdd : Ξ ≤ rationalTag 1 ∈ᴮ addCut C D := by
      rw [addCut_mem]
      exact le_iSup_of_le (⟨(a.val,b), by linarith⟩ : {u : ℚ × ℚ // 1 < u.1+u.2})
        (le_inf inf_le_right hTag)
    have hBot := bSet.mem_congr bSet.bv_refl (inf_le_left.trans (hG.trans hSum)) hAdd
    rw [checkedCut_mem,if_neg (lt_irrefl (1:ℚ))] at hBot
    exact hBot

#print axioms namedCut_complement_strictSublevel

end A4CH
