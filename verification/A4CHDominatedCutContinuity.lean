import A4BooleanDedekindCuts

/-! A dominated finitely additive mass is countably additive when the
reference law has small tails. The argument takes place on conditions in the
Boolean-valued model and permits a different small-tail index on each band. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem cut_has_larger_member {G : B} {C : bSet B}
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (q : ℚ) :
    G ⊓ (rationalTag q ∈ᴮ C) ≤
      ⨆ s : {s : ℚ // q < s}, rationalTag s.val ∈ᴮ C := by
  rw [roundedCutCarrier_mem] at hC
  have hh : G ≤ (rationalTag q ∈ᴮ C) ⟹
      (⨆ r : {r : ℚ // q < r}, rationalTag r.val ∈ᴮ C) :=
    hC.trans (inf_le_right.trans (iInf_le _ q))
  rw [← deduction] at hh
  exact hh

private theorem cut_is_subset {G : B} {C : bSet B}
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) : G ≤ C ⊆ᴮ modelRationalNameCarrier B := by
  rw [roundedCutCarrier_mem] at hC
  exact hC.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))

/-- A strict rational lower test for the increasing limit is a test that
holds for some term. The theorem below verifies that these bits evaluate
to an actual cut in the model. -/
def countableCutSup (C : ℕ → bSet B) : bSet B :=
  cutName (fun q => ⨆ n : ℕ, rationalTag q ∈ᴮ C n)

theorem countableCutSup_mem (C : ℕ → bSet B) (q : ℚ) :
    (rationalTag q ∈ᴮ countableCutSup C) = ⨆ n : ℕ, rationalTag q ∈ᴮ C n :=
  cutName_mem _ _

private theorem partialCut_le_whole {G : B} {P R W : bSet B}
    (hP : G ≤ P ∈ᴮ roundedCutCarrier B)
    (hR : G ≤ checkedCut 0 ⊆ᴮ R)
    (hSplit : G ≤ addCut P R =ᴮ W) :
    G ≤ P ⊆ᴮ W := by
  apply cutSubset_of_checked (cut_is_subset hP)
  intro q
  have hBig := cut_has_larger_member hP q
  refine (le_inf inf_le_left hBig).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro x
  let y : ℚ := (q-x.val)/2
  have hy : y < 0 := by dsimp [y]; linarith [x.property]
  have hxy : q < x.val+y := by dsimp [y]; linarith [x.property]
  have hRy : G ≤ rationalTag y ∈ᴮ R := bSet.mem_of_mem_subset hR (by rw [checkedCut_mem,if_pos hy]; exact le_top)
  have hAt : G ⊓ (rationalTag x.val ∈ᴮ P) ≤ rationalTag q ∈ᴮ addCut P R := by
    rw [addCut_mem]
    exact le_iSup_of_le ⟨(x.val,y),hxy⟩ (le_inf inf_le_right (inf_le_left.trans hRy))
  exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans hSplit) hAt

/-- A dominated remainder tends to zero in the model and the whole mass
is the exact named supremum of the partial sums. The reference tail
assumption is Boolean-valued, so no single external index is required to
make the reference law's tail small on the whole condition. -/
theorem namedCut_eq_countableCutSup_of_dominated_tails (G : B) (W : bSet B)
    (P R M : ℕ → bSet B)
    (hW : G ≤ W ∈ᴮ roundedCutCarrier B)
    (hP : ∀ n, G ≤ P n ∈ᴮ roundedCutCarrier B)
    (hR : ∀ n, G ≤ checkedCut 0 ⊆ᴮ R n)
    (hSplit : ∀ n, G ≤ addCut (P n) (R n) =ᴮ W)
    (hDom : ∀ n, G ≤ R n ⊆ᴮ M n)
    (hTail : ∀ δ : ℚ, 0 < δ → G ≤ ⨆ n : ℕ, M n ⊆ᴮ checkedCut δ) :
    G ≤ W =ᴮ countableCutSup P := by
  apply bSet.subset_ext
  · apply cutSubset_of_checked (cut_is_subset hW)
    intro q
    rw [countableCutSup_mem]
    have hBig := cut_has_larger_member hW q
    refine (le_inf inf_le_left hBig).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro x
    let δ : ℚ := x.val-q
    have hδ : 0 < δ := sub_pos.mpr x.property
    have hTailBand := hTail δ hδ
    refine (le_inf le_rfl (inf_le_left.trans hTailBand)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro n
    let D : B := (G ⊓ (rationalTag x.val ∈ᴮ W)) ⊓ (M n ⊆ᴮ checkedCut δ)
    change D ≤ _
    apply le_iSup_of_le n
    have hDG : D ≤ G := inf_le_left.trans inf_le_left
    have hDD : D ≤ R n ⊆ᴮ checkedCut δ :=
      (le_inf (hDG.trans (hDom n)) inf_le_right).trans bSet.subset_trans
    have hAt : D ≤ rationalTag x.val ∈ᴮ addCut (P n) (R n) :=
      bSet.mem_congr bSet.bv_refl (bSet.bv_symm (hDG.trans (hSplit n)))
        (inf_le_left.trans inf_le_right)
    refine (le_inf le_rfl hAt).trans ?_
    rw [addCut_mem,inf_iSup_eq']
    apply iSup_le
    intro ab
    have hDis : D ⊓ ((rationalTag ab.val.1 ∈ᴮ P n) ⊓ (rationalTag ab.val.2 ∈ᴮ R n)) ≤
        rationalTag ab.val.2 ∈ᴮ checkedCut δ :=
      bSet.mem_of_mem_subset (inf_le_left.trans hDD) (inf_le_right.trans inf_le_right)
    rw [checkedCut_mem] at hDis
    by_cases hb : ab.val.2 < δ
    · have ha : q < ab.val.1 := by dsimp [δ] at hb; linarith [ab.property]
      exact (le_inf (inf_le_left.trans hDG) (inf_le_right.trans inf_le_left)).trans (cut_down (hP n) ha)
    · rw [if_neg hb] at hDis
      exact hDis.trans bot_le
  · apply cutSubset_of_checked (C := countableCutSup P) (le_top.trans (cutName_subset _))
    intro q
    rw [countableCutSup_mem,inf_iSup_eq']
    exact iSup_le fun n => bSet.mem_of_mem_subset
      (inf_le_left.trans (partialCut_le_whole (hP n) (hR n) (hSplit n))) inf_le_right

#print axioms namedCut_eq_countableCutSup_of_dominated_tails

end A4CH

