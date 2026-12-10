import A4CHAtomicFiberAdmissible

/-! The first eligible selected atomic fiber predictor is a genuine
functional and total rule, with a typed default on the uncovered set. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def atomicRuleTestRestriction (X U J R : bSet B) : bSet B :=
  namedPairRelation U X (fun i x => (i ∈ᴮ J) ⊓ (bSet.pair i x ∈ᴮ R))

private theorem atomicRuleTestRestriction_pair (X U J R j x : bSet B) :
    (bSet.pair j x ∈ᴮ atomicRuleTestRestriction X U J R) =
      ((j ∈ᴮ U) ⊓ (x ∈ᴮ X)) ⊓ ((j ∈ᴮ J) ⊓ (bSet.pair j x ∈ᴮ R)) :=
  namedPairRelation_mem U X _ (fun _ => bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_left)
    (fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right) j x

private theorem atomicSelected_pair (X U J R x j : bSet B) :
    (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) = ((x ∈ᴮ X) ⊓ (j ∈ᴮ U)) ⊓
      earliestValue U (fun k => bSet.pair k x ∈ᴮ atomicRuleTestRestriction X U J R) j :=
  namedEarliestTestGraph_pair X U _ x j

private theorem atomicSelected_on_cover {Γ : B} {X U J R x : bSet B}
    (hOrd : Γ ≤ bSet.Ord U) (hSub : Γ ≤ J ⊆ᴮ U)
    (hCover : Γ ≤ x ∈ᴮ namedBadUnion X J R) :
    Γ ≤ ⨆ j : bSet B, bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R := by
  rw [namedBadUnion_mem] at hCover
  let P (j : bSet B) := bSet.pair j x ∈ᴮ atomicRuleTestRestriction X U J R
  have hx := hCover.trans inf_le_left
  have he : Γ ≤ ⨆ j : bSet B, (j ∈ᴮ U) ⊓ P j := by
    refine (le_inf le_rfl (hCover.trans inf_le_right)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    apply le_iSup_of_le j
    have hU : Γ ⊓ ((j ∈ᴮ J) ⊓ (bSet.pair j x ∈ᴮ R)) ≤ j ∈ᴮ U :=
      bSet.mem_of_mem_subset (inf_le_left.trans hSub) (inf_le_right.trans inf_le_left)
    change _ ≤ (j ∈ᴮ U) ⊓ (bSet.pair j x ∈ᴮ atomicRuleTestRestriction X U J R)
    rw [atomicRuleTestRestriction_pair]
    exact le_inf hU (le_inf (le_inf hU (inf_le_left.trans hx)) inf_le_right)
  refine (le_inf hx (earliestValue_exists P bSet.B_ext_pair_mem_left
    (hOrd.trans (inf_le_left.trans inf_le_right)) he)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  apply le_iSup_of_le j
  rw [atomicSelected_pair]
  exact le_inf (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_left))) inf_le_right

private theorem atomicSelected_covers {Γ : B} {X U J R x j : bSet B}
    (h : Γ ≤ bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) :
    Γ ≤ x ∈ᴮ namedBadUnion X J R := by
  have hR : Γ ≤ bSet.pair j x ∈ᴮ atomicRuleTestRestriction X U J R :=
    (h.trans_eq (atomicSelected_pair X U J R x j)).trans
      (inf_le_right.trans (inf_le_left.trans inf_le_right))
  rw [atomicRuleTestRestriction_pair] at hR
  rw [namedBadUnion_mem]
  exact le_inf (hR.trans (inf_le_left.trans inf_le_right)) (le_iSup_of_le j (hR.trans inf_le_right))

private def atomicFiberOutput (X U J R L default x y : bSet B) : B :=
  (⨆ j : bSet B, (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R) ⊓
    (bSet.pair (bSet.pair j x) y ∈ᴮ L)) ⊔ ((x ∈ᴮ namedBadUnion X J R)ᶜ ⊓ (y =ᴮ default))

private theorem atomicFiberOutput_single {Γ : B} {X U J R L default x y z : bSet B}
    (hOrd : Γ ≤ bSet.Ord U) (hLabel : Γ ≤ bSet.is_func L)
    (hy : Γ ≤ atomicFiberOutput X U J R L default x y)
    (hz : Γ ≤ atomicFiberOutput X U J R L default x z) : Γ ≤ y =ᴮ z := by
  let W := namedSelectedAtomicTest X U J R
  let A (j y : bSet B) := (bSet.pair x j ∈ᴮ W) ⊓ (bSet.pair (bSet.pair j x) y ∈ᴮ L)
  let C := x ∈ᴮ namedBadUnion X J R
  let E (y : bSet B) := Cᶜ ⊓ (y =ᴮ default)
  have hall : Γ ≤ ((⨆ j : bSet B, A j y) ⊔ E y) ⊓ ((⨆ k : bSet B, A k z) ⊔ E z) := le_inf hy hz
  refine (le_inf le_rfl hall).trans ?_
  simp only [inf_sup_left,inf_sup_right]
  apply sup_le
  · apply sup_le
    · rw [iSup_inf_eq',inf_iSup_eq']
      apply iSup_le
      intro j
      rw [inf_iSup_eq',inf_iSup_eq']
      apply iSup_le
      intro k
      let Δ := Γ ⊓ (A j y ⊓ A k z)
      have hΓ : Δ ≤ Γ := inf_le_left
      have hW : Γ ≤ bSet.is_func W := namedEarliestTestGraph_functional X U (atomicRuleTestRestriction X U J R) hOrd
      have he : Δ ≤ j =ᴮ k := bSet.eq_of_is_func_of_eq (hΓ.trans hW) bSet.bv_refl
        (inf_le_right.trans (inf_le_left.trans inf_le_left)) (inf_le_right.trans (inf_le_right.trans inf_le_left))
      exact bSet.eq_of_is_func_of_eq (hΓ.trans hLabel) (bSet.pair_congr he bSet.bv_refl)
        (inf_le_right.trans (inf_le_left.trans inf_le_right)) (inf_le_right.trans (inf_le_right.trans inf_le_right))
    · rw [inf_iSup_eq',inf_iSup_eq']
      apply iSup_le
      intro k
      exact ((le_inf (atomicSelected_covers (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans_eq inf_compl_eq_bot).trans bot_le
  · apply sup_le
    · rw [iSup_inf_eq',inf_iSup_eq']
      apply iSup_le
      intro j
      exact ((le_inf (atomicSelected_covers (inf_le_right.trans (inf_le_left.trans inf_le_left)))
        (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans_eq inf_compl_eq_bot).trans bot_le
    · exact bSet.bv_trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right)))

theorem namedAtomicSelectedPredictor_is_function {Γ : B} (X U J Y R L default : bSet B)
    (hOrd : Γ ≤ bSet.Ord U) (hSub : Γ ≤ J ⊆ᴮ U) (hLabel : Γ ≤ bSet.is_func' (bSet.prod U X) Y L)
    (hd : Γ ≤ default ∈ᴮ Y) :
    Γ ≤ bSet.is_function X Y (namedAtomicSelectedPredictor X U J Y R L default) := by
  let Q := namedAtomicSelectedPredictor X U J Y R L default
  let P := atomicFiberOutput X U J R L default
  have hMem (x y : bSet B) : (bSet.pair x y ∈ᴮ Q) = ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ P x y :=
    namedAtomicSelectedPredictor_pair X U J Y R L default x y
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · apply le_iInf
    intro x
    apply le_iInf
    intro w
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction]
    let Δ := (Γ ⊓ ((bSet.pair x y ∈ᴮ Q) ⊓ (bSet.pair w z ∈ᴮ Q))) ⊓ (x =ᴮ w)
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have hy : Δ ≤ bSet.pair x y ∈ᴮ Q := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hz : Δ ≤ bSet.pair x z ∈ᴮ Q :=
      (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans
        (bSet.B_ext_pair_mem_left w x)
    exact atomicFiberOutput_single (hΓ.trans hOrd) (hΓ.trans (hLabel.trans inf_le_left))
      ((hy.trans_eq (hMem x y)).trans inf_le_right) ((hz.trans_eq (hMem x z)).trans inf_le_right)
  · apply le_iInf
    intro x
    rw [← deduction]
    let Δ := Γ ⊓ (x ∈ᴮ X)
    let e := x ∈ᴮ namedBadUnion X J R
    have he : Δ = (Δ ⊓ e) ⊔ (Δ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    change Δ ≤ _
    rw [he]
    apply sup_le
    · have hs := atomicSelected_on_cover
        (inf_le_left.trans (inf_le_left.trans hOrd)) (inf_le_left.trans (inf_le_left.trans hSub))
        (show Δ ⊓ e ≤ x ∈ᴮ namedBadUnion X J R from inf_le_right)
      refine (le_inf le_rfl hs).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro j
      let Θ := (Δ ⊓ e) ⊓ (bSet.pair x j ∈ᴮ namedSelectedAtomicTest X U J R)
      have hx : Θ ≤ x ∈ᴮ X := inf_le_left.trans (inf_le_left.trans inf_le_right)
      have hΓ : Θ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
      have hj : Θ ≤ j ∈ᴮ U := (inf_le_right.trans_eq (atomicSelected_pair X U J R x j)).trans
        (inf_le_left.trans inf_le_right)
      have hAt : Θ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair j x) y ∈ᴮ L) :=
        (le_inf (hΓ.trans ((hLabel.trans inf_le_right).trans (iInf_le _ (bSet.pair j x))))
          (bSet.prod_mem hj hx)).trans bv_imp_elim
      refine (le_inf le_rfl hAt).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro y
      apply le_iSup_of_le y
      rw [hMem]
      exact le_inf (inf_le_right.trans inf_le_left)
        (le_inf (le_inf (inf_le_left.trans hx) (inf_le_right.trans inf_le_left))
          ((le_iSup_of_le j (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))).trans le_sup_left))
    · apply le_iSup_of_le default
      rw [hMem]
      have hd' : Δ ⊓ eᶜ ≤ default ∈ᴮ Y := inf_le_left.trans (inf_le_left.trans hd)
      exact le_inf hd' (le_inf (le_inf (inf_le_left.trans inf_le_right) hd')
        ((le_inf inf_le_right bSet.bv_refl).trans le_sup_right))

#print axioms namedAtomicSelectedPredictor_is_function

end A4CH
