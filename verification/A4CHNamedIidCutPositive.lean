import A4CHNamedIidProbability
import A4CHNamedScoreSup

/-! Strict positivity of actual named masses is stable under finite
iid products. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedUnitCut_nonzero_iff_positiveBit {G : B} {C : bSet B}
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (h₀ : G ≤ checkedCut 0 ⊆ᴮ C) :
    G ⊓ (C =ᴮ checkedCut 0)ᶜ = G ⊓ (rationalTag 0 ∈ᴮ C) := by
  let D := G ⊓ (rationalTag 0 ∈ᴮ C)ᶜ
  have hZero : D ≤ C =ᴮ checkedCut 0 := by
    apply bSet.subset_ext ?_ (inf_le_left.trans h₀)
    apply cutSubset_of_checked (roundedCut_subset (inf_le_left.trans hC))
    intro q
    rw [checkedCut_mem]
    by_cases hq : q < 0
    · rw [if_pos hq]; exact le_top
    rw [if_neg hq]
    have hp : D ⊓ (rationalTag q ∈ᴮ C) ≤ rationalTag 0 ∈ᴮ C := by
      rcases eq_or_lt_of_le (le_of_not_gt hq) with h | h
      · rw [← h]; exact inf_le_right
      · exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (cut_down hC h)
    exact (le_inf hp (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le
  have hNonzero : G ⊓ (rationalTag 0 ∈ᴮ C) ≤ (C =ᴮ checkedCut 0)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have h := bSet.mem_congr bSet.bv_refl inf_le_right (inf_le_left.trans inf_le_right :
      (G ⊓ (rationalTag 0 ∈ᴮ C)) ⊓ (C =ᴮ checkedCut 0) ≤ rationalTag 0 ∈ᴮ C)
    simpa only [checkedCut_mem,lt_irrefl,if_false] using h
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left hNonzero)
  rw [← compl_compl (rationalTag 0 ∈ᴮ C),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  have he : (G ⊓ (C =ᴮ checkedCut 0)ᶜ) ⊓ (rationalTag 0 ∈ᴮ C)ᶜ ≤ D :=
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  exact (le_inf (he.trans hZero) (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le

theorem namedNonnegativeMulCut_positiveBit {G : B} {C D : bSet B}
    (hc : G ≤ C ∈ᴮ roundedCutCarrier B) (hd : G ≤ D ∈ᴮ roundedCutCarrier B)
    (hC : G ≤ rationalTag 0 ∈ᴮ C) (hD : G ≤ rationalTag 0 ∈ᴮ D) :
    G ≤ rationalTag 0 ∈ᴮ nonnegativeMulCut C D := by
  have hExists (A : bSet B) (ht : G ≤ A ∈ᴮ roundedCutCarrier B) (h0 : G ≤ rationalTag 0 ∈ᴮ A) :
      G ≤ ⨆ q : {q : ℚ // 0 < q}, rationalTag q.val ∈ᴮ A := by
    have h := (ht.trans_eq (roundedCutCarrier_mem A)).trans (inf_le_right.trans (iInf_le _ (0:ℚ)))
    exact (le_inf h h0).trans bv_imp_elim
  refine (le_inf (hExists C hc hC) (hExists D hd hD)).trans ?_
  rw [nonnegativeMulCut_mem,if_neg (lt_irrefl _),iSup_inf_eq']
  apply iSup_le
  intro a
  rw [inf_iSup_eq']
  apply iSup_le
  intro b
  exact le_iSup_of_le ⟨(a.val,b.val),a.property,b.property,mul_pos a.property b.property⟩ le_rfl

theorem namedIidCutProduct_positiveBit {G : B} (r : ℕ) (C : Fin r → bSet B)
    (hType : ∀ i, G ≤ C i ∈ᴮ roundedCutCarrier B)
    (hUpper : ∀ i, G ≤ C i ⊆ᴮ checkedCut 1)
    (hPos : ∀ i, G ≤ rationalTag 0 ∈ᴮ C i) :
    (G ≤ namedIidCutProduct r C ∈ᴮ roundedCutCarrier B) ∧
      (G ≤ namedIidCutProduct r C ⊆ᴮ checkedCut 1) ∧
      G ≤ rationalTag 0 ∈ᴮ namedIidCutProduct r C := by
  induction r with
  | zero =>
    refine ⟨le_top.trans (checkedCut_typed 1),bSet.subset_self,?_⟩
    change G ≤ rationalTag 0 ∈ᴮ checkedCut 1
    rw [checkedCut_mem,if_pos zero_lt_one]
    exact le_top
  | succ r ih =>
    obtain ⟨hT,hU,hP⟩ := ih (C ∘ Fin.succ) (fun i => hType i.succ) (fun i => hUpper i.succ) (fun i => hPos i.succ)
    have hn := nonnegativeMulCut_unit (hUpper 0) hU
    exact ⟨hn.1,hn.2.2,namedNonnegativeMulCut_positiveBit (hType 0) hT (hPos 0) hP⟩

#print axioms namedUnitCut_nonzero_iff_positiveBit
#print axioms namedIidCutProduct_positiveBit

end A4CH
