import A4CHNamedSignedApproximation

/-! Finite variational estimates for signed named masses. Adding a positive
piece or removing a negative piece contradicts a near-optimal choice. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem upper_add_test {G : B} {C D : bSet B} (c d : ℚ)
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (hD : G ≤ D ∈ᴮ roundedCutCarrier B)
    (hc : G ≤ (rationalTag c ∈ᴮ C)ᶜ) (hd : G ≤ (rationalTag d ∈ᴮ D)ᶜ) :
    G ≤ (rationalTag (c+d) ∈ᴮ addCut C D)ᶜ := by
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le,addCut_mem,inf_iSup_eq']
  apply iSup_le
  intro ab
  rcases ab with ⟨⟨a,b⟩,hab⟩
  let H : B := G ⊓ ((rationalTag a ∈ᴮ C) ⊓ (rationalTag b ∈ᴮ D))
  change H ≤ ⊥
  by_cases h : c < a
  · have hIn := (le_inf (inf_le_left : H ≤ G) (inf_le_right.trans inf_le_left)).trans (cut_down hC h)
    exact (le_inf hIn (inf_le_left.trans hc)).trans inf_compl_eq_bot.le
  · have h' : d < b := by linarith [le_of_not_gt h]
    have hIn := (le_inf (inf_le_left : H ≤ G) (inf_le_right.trans inf_le_right)).trans (cut_down hD h')
    exact (le_inf hIn (inf_le_left.trans hd)).trans inf_compl_eq_bot.le

private theorem cut_is_rounded_at {G : B} {C : bSet B}
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (p : ℚ) :
    G ⊓ (rationalTag p ∈ᴮ C) ≤ ⨆ q : {q : ℚ // p < q}, rationalTag q.val ∈ᴮ C := by
  rw [roundedCutCarrier_mem] at hC
  have hh : G ≤ (rationalTag p ∈ᴮ C) ⟹
      (⨆ r : {r : ℚ // p < r}, rationalTag r.val ∈ᴮ C) :=
    hC.trans (inf_le_right.trans (iInf_le _ p))
  rw [← deduction] at hh
  exact hh

private theorem lower_add_test {G : B} {C D : bSet B} (c d : ℚ)
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B)
    (hc : G ≤ rationalTag c ∈ᴮ C) (hd : G ≤ rationalTag d ∈ᴮ D) :
    G ≤ rationalTag (c+d) ∈ᴮ addCut C D := by
  rw [addCut_mem]
  have hL : G ≤ ⨆ r : {r : ℚ // c < r}, rationalTag r.val ∈ᴮ C :=
    (le_inf le_rfl hc).trans (cut_is_rounded_at hC c)
  refine (le_inf hd hL).trans ?_
  rw [inf_iSup_eq']
  exact iSup_le fun r => le_iSup_of_le ⟨(r.val,d),by have hr := r.property; dsimp; linarith⟩
    (le_inf inf_le_right inf_le_left)

private theorem not_mem_congr_on {G : B} {C D : bSet B} {q : ℚ}
    (hEq : G ≤ C =ᴮ D) (hNot : G ≤ (rationalTag q ∈ᴮ C)ᶜ) :
    G ≤ (rationalTag q ∈ᴮ D)ᶜ := by
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  have h := bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hEq))
    (inf_le_right : G ⊓ (rationalTag q ∈ᴮ D) ≤ rationalTag q ∈ᴮ D)
  exact (le_inf h (inf_le_left.trans hNot)).trans inf_compl_eq_bot.le

/-- Positive signed lower tests add over exact decompositions of the two
named real charges. -/
theorem namedDifferenceAbove_add_of_eq {G : B} {C D E F U V : bSet B} (r s : ℚ)
    (hU : G ≤ addCut C E =ᴮ U) (hV : G ≤ addCut D F =ᴮ V)
    (hD : G ≤ D ∈ᴮ roundedCutCarrier B) (hF : G ≤ F ∈ᴮ roundedCutCarrier B) :
    G ⊓ (namedDifferenceAbove C D r ⊓ namedDifferenceAbove E F s) ≤
      namedDifferenceAbove U V (r+s) := by
  unfold namedDifferenceAbove
  rw [iSup_inf_eq,inf_iSup_eq']
  apply iSup_le
  intro ab
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro cd
  rcases ab with ⟨⟨a,b⟩,hab⟩
  rcases cd with ⟨⟨c,d⟩,hcd⟩
  let H : B := G ⊓ (((rationalTag a ∈ᴮ C) ⊓ (rationalTag b ∈ᴮ D)ᶜ) ⊓
    ((rationalTag c ∈ᴮ E) ⊓ (rationalTag d ∈ᴮ F)ᶜ))
  change H ≤ _
  obtain ⟨x,hxlo,hxhi⟩ := exists_between (show r+s+(b+d) < a+c by linarith)
  have hX : H ≤ rationalTag x ∈ᴮ addCut C E := by
    rw [addCut_mem]
    exact le_iSup_of_le ⟨(a,c),hxhi⟩ (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (inf_le_right.trans (inf_le_right.trans inf_le_left)))
  have hIn : H ≤ rationalTag x ∈ᴮ U := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hU) hX
  have hOut : H ≤ (rationalTag (b+d) ∈ᴮ V)ᶜ := not_mem_congr_on (inf_le_left.trans hV)
    (upper_add_test b d (inf_le_left.trans hD) (inf_le_left.trans hF)
      (inf_le_right.trans (inf_le_left.trans inf_le_right)) (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  exact le_iSup_of_le ⟨(x,b+d),by linarith⟩ (le_inf hIn hOut)

private theorem lower_remove_test {G : B} {C E U : bSet B} (a d : ℚ)
    (hU : G ≤ addCut C E =ᴮ U)
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (hE : G ≤ E ∈ᴮ roundedCutCarrier B)
    (ha : G ≤ rationalTag a ∈ᴮ U) (hd : G ≤ (rationalTag d ∈ᴮ E)ᶜ) :
    G ≤ rationalTag (a-d) ∈ᴮ C := by
  have hh := bSet.mem_congr bSet.bv_refl (bSet.bv_symm hU) ha
  rw [addCut_mem] at hh
  refine (le_inf le_rfl hh).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro ce
  rcases ce with ⟨⟨c,e⟩,hce⟩
  let H : B := G ⊓ ((rationalTag c ∈ᴮ C) ⊓ (rationalTag e ∈ᴮ E))
  change H ≤ _
  by_cases he : e ≤ d
  · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (cut_down hC (show a-d < c by linarith))
  · have hIn := (le_inf (inf_le_left : H ≤ G) (inf_le_right.trans inf_le_right)).trans
      (cut_down hE (lt_of_not_ge he))
    exact ((le_inf hIn (inf_le_left.trans hd)).trans inf_compl_eq_bot.le).trans bot_le

private theorem upper_remove_test {G : B} {D F V : bSet B} (b c : ℚ)
    (hV : G ≤ addCut D F =ᴮ V) (hD : G ≤ D ∈ᴮ roundedCutCarrier B)
    (hb : G ≤ (rationalTag b ∈ᴮ V)ᶜ) (hc : G ≤ rationalTag c ∈ᴮ F) :
    G ≤ (rationalTag (b-c) ∈ᴮ D)ᶜ := by
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  have hh := lower_add_test (b-c) c (inf_le_left.trans hD) (le_rfl.trans inf_le_right)
    (inf_le_left.trans hc)
  rw [sub_add_cancel] at hh
  have hAt := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hV) hh
  exact (le_inf hAt (inf_le_left.trans hb)).trans inf_compl_eq_bot.le

/-- Removing a piece with negative signed mass increases the remaining
signed mass by at least the corresponding strict lower amount. -/
theorem namedDifferenceAbove_remove_of_eq {G : B} {C D E F U V : bSet B} (r s : ℚ)
    (hU : G ≤ addCut C E =ᴮ U) (hV : G ≤ addCut D F =ᴮ V)
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (hD : G ≤ D ∈ᴮ roundedCutCarrier B)
    (hE : G ≤ E ∈ᴮ roundedCutCarrier B) :
    G ⊓ (namedDifferenceAbove U V r ⊓ namedDifferenceAbove F E s) ≤
      namedDifferenceAbove C D (r+s) := by
  unfold namedDifferenceAbove
  rw [iSup_inf_eq,inf_iSup_eq']
  apply iSup_le
  intro ab
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro cd
  rcases ab with ⟨⟨a,b⟩,hab⟩
  rcases cd with ⟨⟨c,d⟩,hcd⟩
  let H : B := G ⊓ (((rationalTag a ∈ᴮ U) ⊓ (rationalTag b ∈ᴮ V)ᶜ) ⊓
    ((rationalTag c ∈ᴮ F) ⊓ (rationalTag d ∈ᴮ E)ᶜ))
  change H ≤ _
  have hIn := lower_remove_test (G := H) a d (inf_le_left.trans hU) (inf_le_left.trans hC)
    (inf_le_left.trans hE) (inf_le_right.trans (inf_le_left.trans inf_le_left))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))
  have hOut := upper_remove_test (G := H) b c (inf_le_left.trans hV) (inf_le_left.trans hD)
    (inf_le_right.trans (inf_le_left.trans inf_le_right))
    (inf_le_right.trans (inf_le_right.trans inf_le_left))
  exact le_iSup_of_le ⟨(a-d,b-c),by linarith⟩ (le_inf hIn hOut)

/-- A strict positive increment cannot be attainable at a chosen
ε-optimal named event. The increment can come from adjoining a disjoint
piece or removing a negative piece, as proved by the arithmetic above. -/
theorem named_approximate_mass_maximizer_no_large_change {G : B}
    {σ U V : bSet B} {above : bSet B → ℚ → B} {ε : ℚ}
    (hNear : G ≤ ⨆ q : ℚ, above U q ⊓ (namedMassSupAbove σ above (q+ε))ᶜ)
    (hV : G ≤ V ∈ᴮ σ) {increment : B}
    (hInc : ∀ q : ℚ, G ⊓ (above U q ⊓ increment) ≤ above V (q+ε)) :
    G ≤ incrementᶜ := by
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  refine (le_inf le_rfl (inf_le_left.trans hNear)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro q
  let H := (G ⊓ increment) ⊓ (above U q ⊓ (namedMassSupAbove σ above (q+ε))ᶜ)
  change H ≤ ⊥
  have hAbove : H ≤ above V (q+ε) :=
    (le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right))).trans (hInc q)
  have hMax : H ≤ namedMassSupAbove σ above (q+ε) :=
    le_iSup_of_le V (le_inf (inf_le_left.trans (inf_le_left.trans hV)) hAbove)
  exact (le_inf hMax (inf_le_right.trans inf_le_right)).trans inf_compl_eq_bot.le

#print axioms namedDifferenceAbove_add_of_eq
#print axioms namedDifferenceAbove_remove_of_eq
#print axioms named_approximate_mass_maximizer_no_large_change

end A4CH

