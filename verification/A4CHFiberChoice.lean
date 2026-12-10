import A4CHMixedSections

/-! A Boolean choice graph assembles actual fiber rules. The choice of
a local rule is made on the training/observation key, before testing. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def firstNamedRow {I : Type} (w : I → B) (i : I) : B :=
  w i ⊓ (⨆ j : {j : I // WellOrderingRel j i}, w j.val)ᶜ

private theorem firstNamedRow_cover {I : Type} (w : I → B) :
    (⨆ i : I, w i) ≤ ⨆ i : I, firstNamedRow w i := by
  apply iSup_le
  intro i
  induction i using WellOrderingRel.isWellOrder.wf.induction with
  | h i ih =>
    let E : B := ⨆ j : {j : I // WellOrderingRel j i}, w j.val
    have he : w i = (w i ⊓ Eᶜ) ⊔ (w i ⊓ E) := by rw [← inf_sup_left,compl_sup_eq_top,inf_top_eq]
    rw [he]
    exact sup_le (le_iSup (firstNamedRow w) i)
      (inf_le_right.trans (iSup_le fun j : {j : I // WellOrderingRel j i} => ih j.val j.property))

private theorem firstNamedRow_disjoint {I : Type} (w : I → B) (i j : I) (hne : i ≠ j) :
    firstNamedRow w i ⊓ firstNamedRow w j ≤ ⊥ := by
  have h (i j : I) (hlt : WellOrderingRel i j) : firstNamedRow w i ⊓ firstNamedRow w j ≤ ⊥ := by
    have hp : firstNamedRow w i ⊓ firstNamedRow w j ≤ ⨆ k : {k : I // WellOrderingRel k j}, w k.val :=
      inf_le_left.trans (inf_le_left.trans (le_iSup_of_le ⟨i,hlt⟩ le_rfl))
    exact (le_inf hp (inf_le_right.trans inf_le_right)).trans_eq inf_compl_eq_bot
  rcases trichotomous_of WellOrderingRel i j with p | e | p
  · exact h i j p
  · exact (hne e).elim
  · exact (inf_comm _ _).le.trans (h j i p)

/-- A total extensional relation between two named carriers has a
functional refinement. One whole fiber rule can be chosen this way. -/
theorem exists_namedFunctionalChoice {Γ : B} {D Y : bSet B} (P : bSet B → bSet B → B)
    (hPX : ∀ y, bSet.B_ext (fun x => P x y)) (hPY : ∀ x, bSet.B_ext (P x))
    (hEach : Γ ≤ ⨅ x : bSet B, (x ∈ᴮ D) ⟹ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ P x y) :
    ∃ G : bSet B, Γ ≤ bSet.is_function D Y G ∧
      Γ ≤ ⨅ x : bSet B, ⨅ y : bSet B, (bSet.pair x y ∈ᴮ G) ⟹ P x y := by
  have hAt (i : D.type) : ∃ y : bSet B, Γ ⊓ D.bval i ≤ ((y ∈ᴮ Y) ⊓ P (D.func i) y) := by
    apply bSet.exists_convert _ (bSet.B_ext_inf bSet.B_ext_mem_left (hPY _))
    exact (le_inf (inf_le_left.trans (hEach.trans (iInf_le _ (D.func i))))
      (inf_le_right.trans (bSet.mem_mk' D i))).trans bv_imp_elim
  choose F hF using hAt
  let w (q : bSet B) (i : D.type) := D.bval i ⊓ (q =ᴮ D.func i)
  let Ch (q y : bSet B) := ⨆ i : D.type, firstNamedRow (w q) i ⊓ (y =ᴮ F i)
  have hRow (i : D.type) : bSet.B_ext (fun q => firstNamedRow (w q) i) :=
    bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)
      (bSet.B_ext_neg (h := bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)))
  let G := namedPairRelation D Y Ch
  have hMem (q y : bSet B) :
      (bSet.pair q y ∈ᴮ G) = ((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ Ch q y :=
    namedPairRelation_mem D Y Ch
      (fun _ => bSet.B_ext_iSup (h := fun i => bSet.B_ext_inf (hRow i) bSet.B_ext_const))
      (fun _ => bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)) q y
  refine ⟨G,le_inf (le_inf ?_ ?_) bSet.subset.mk_subset,?_⟩
  · apply le_iInf
    intro q
    apply le_iInf
    intro r
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction]
    let Δ := (Γ ⊓ ((bSet.pair q y ∈ᴮ G) ⊓ (bSet.pair r z ∈ᴮ G))) ⊓ (q =ᴮ r)
    have hy : Δ ≤ bSet.pair q y ∈ᴮ G := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hz : Δ ≤ bSet.pair q z ∈ᴮ G := (le_inf (bSet.bv_symm inf_le_right)
      (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans (bSet.B_ext_pair_mem_left r q)
    have hBoth : Δ ≤ Ch q y ⊓ Ch q z :=
      le_inf ((hy.trans_eq (hMem q y)).trans inf_le_right) ((hz.trans_eq (hMem q z)).trans inf_le_right)
    refine hBoth.trans ?_
    unfold Ch
    rw [iSup_inf_eq']
    apply iSup_le
    intro i
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    by_cases he : i = j
    · subst j
      exact bSet.bv_trans (inf_le_left.trans inf_le_right) (bSet.bv_symm (inf_le_right.trans inf_le_right))
    · exact ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
        (firstNamedRow_disjoint (w q) i j he)).trans bot_le
  · apply le_iInf
    intro q
    rw [← deduction]
    let Δ := Γ ⊓ (q ∈ᴮ D)
    have hCover : Δ ≤ ⨆ i : D.type, firstNamedRow (w q) i := by
      have h : Δ ≤ ⨆ i : D.type, w q i := by
        unfold w
        rw [← bSet.mem_unfold]
        exact inf_le_right
      exact h.trans (firstNamedRow_cover (w q))
    refine (le_inf le_rfl hCover).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le (F i)
    rw [hMem]
    have hY : Δ ⊓ firstNamedRow (w q) i ≤ F i ∈ᴮ Y :=
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans
        ((hF i).trans inf_le_left)
    exact le_inf hY (le_inf (le_inf (inf_le_left.trans inf_le_right) hY)
      (le_iSup_of_le i (le_inf inf_le_right bSet.bv_refl)))
  · apply le_iInf
    intro q
    apply le_iInf
    intro y
    rw [← deduction,hMem]
    have he : Γ ⊓ (((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ Ch q y) ≤ Ch q y := inf_le_right.trans inf_le_right
    have hΓ : Γ ⊓ (((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ Ch q y) ≤ Γ := inf_le_left
    refine (le_inf hΓ he).trans ?_
    unfold Ch
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Δ := Γ ⊓ (firstNamedRow (w q) i ⊓ (y =ᴮ F i))
    change Δ ≤ _
    have hq : Δ ≤ q =ᴮ D.func i :=
      inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    have hY : Δ ≤ P (D.func i) (F i) :=
      (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))).trans
        ((hF i).trans inf_le_right)
    have hr : Δ ≤ P q (F i) := (le_inf (bSet.bv_symm hq) hY).trans (hPX _ (D.func i) q)
    exact (le_inf (bSet.bv_symm (inf_le_right.trans inf_le_right)) hr).trans (hPY q (F i) y)

#print axioms exists_namedFunctionalChoice

end A4CH



