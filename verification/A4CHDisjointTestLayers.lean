import A4CHNamedSigmaOps

/-! The order on omega-one gives measurable disjoint layers of the
indexed tests. The positive layers select an essential subfamily. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedEarliestTestGraph (X U R : bSet B) : bSet B :=
  namedPairRelation X U (fun x i => earliestValue U (fun j => bSet.pair j x ∈ᴮ R) i)

private theorem earliestTest_point_ext (U R i : bSet B) :
    bSet.B_ext (fun x => earliestValue U (fun j => bSet.pair j x ∈ᴮ R) i) :=
  bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)
    (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp
      (h₁ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right) (h₂ := bSet.B_ext_const)))

theorem namedEarliestTestGraph_pair (X U R x i : bSet B) :
    (bSet.pair x i ∈ᴮ namedEarliestTestGraph X U R) = ((x ∈ᴮ X) ⊓ (i ∈ᴮ U)) ⊓
      earliestValue U (fun j => bSet.pair j x ∈ᴮ R) i :=
  namedPairRelation_mem X U _ (earliestTest_point_ext U R)
    (fun _ => earliestValue_ext U bSet.B_ext_pair_mem_left) x i

theorem namedEarliestTestGraph_functional {Γ : B} (X U R : bSet B) (hOrd : Γ ≤ bSet.Ord U) :
    Γ ≤ bSet.is_func (namedEarliestTestGraph X U R) := by
  apply le_iInf
  intro x
  apply le_iInf
  intro y
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  rw [← deduction,← deduction,namedEarliestTestGraph_pair,namedEarliestTestGraph_pair]
  let P (x i : bSet B) := earliestValue U (fun k => bSet.pair k x ∈ᴮ R) i
  let Δ := (Γ ⊓ ((((x ∈ᴮ X) ⊓ (i ∈ᴮ U)) ⊓ P x i) ⊓ (((y ∈ᴮ X) ⊓ (j ∈ᴮ U)) ⊓ P y j))) ⊓ (x =ᴮ y)
  change Δ ≤ i =ᴮ j
  have hI : Δ ≤ P x i := inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
  have hJ : Δ ≤ P x j := (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (inf_le_right.trans
        (inf_le_right.trans inf_le_right)))).trans (earliestTest_point_ext U R j y x)
  exact earliestValue_unique (inf_le_left.trans (inf_le_left.trans hOrd)) hI hJ

def namedEarliestTestLayer (X U R i : bSet B) : bSet B :=
  namedLabelFiber X (namedEarliestTestGraph X U R) i

theorem namedEarliestTestLayer_mem (X U R i x : bSet B) :
    (x ∈ᴮ namedEarliestTestLayer X U R i) =
      (x ∈ᴮ X) ⊓ earliestValue U (fun j => bSet.pair j x ∈ᴮ R) i := by
  unfold namedEarliestTestLayer
  rw [namedLabelFiber_mem,namedEarliestTestGraph_pair]
  let P := earliestValue U (fun j => bSet.pair j x ∈ᴮ R) i
  have hi : P ≤ i ∈ᴮ U := inf_le_left.trans inf_le_left
  exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (le_inf inf_le_left (inf_le_right.trans hi)) inf_le_right))

theorem namedEarliestTestLayer_congr (X U R : bSet B) {Γ : B} {i j : bSet B}
    (h : Γ ≤ i =ᴮ j) : Γ ≤ namedEarliestTestLayer X U R i =ᴮ namedEarliestTestLayer X U R j := by
  have step (i j : bSet B) (he : Γ ≤ i =ᴮ j) : Γ ≤ namedEarliestTestLayer X U R i ⊆ᴮ namedEarliestTestLayer X U R j := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedEarliestTestLayer_mem,namedEarliestTestLayer_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans he) (inf_le_right.trans inf_le_right)).trans
        (earliestValue_ext U bSet.B_ext_pair_mem_left i j))
  exact bSet.subset_ext (step i j h) (step j i (bSet.bv_symm h))

private theorem namedEarliestTestLayer_eq_relative {Γ : B} {X U R i : bSet B}
    (hi : Γ ≤ i ∈ᴮ U) (hSub : Γ ≤ i ⊆ᴮ U) :
    Γ ≤ namedEarliestTestLayer X U R i =ᴮ
      namedRelativeComplement X (namedUnion₂ (namedRelativeComplement X (namedRelationSection X R i))
        (namedBadUnion X i R)) := by
  let L := namedEarliestTestLayer X U R i
  let A := namedRelationSection X R i
  let T := namedBadUnion X i R
  let C := namedRelativeComplement X (namedUnion₂ (namedRelativeComplement X A) T)
  have hc (x : bSet B) : (x ∈ᴮ C) = ((x ∈ᴮ X) ⊓ (x ∈ᴮ A)) ⊓ (x ∈ᴮ T)ᶜ := by
    unfold C
    rw [namedRelativeComplement_mem,namedUnion₂_mem,namedRelativeComplement_mem,compl_sup,compl_inf,compl_compl]
    rw [← inf_assoc,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  change Γ ≤ L =ᴮ C
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedEarliestTestLayer_mem,hc,namedRelationSection_mem]
    let P := earliestValue U (fun j => bSet.pair j x ∈ᴮ R) i
    let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ P)
    have hX : Δ ≤ x ∈ᴮ X := inf_le_right.trans inf_le_left
    have hP : Δ ≤ P := inf_le_right.trans inf_le_right
    apply le_inf (le_inf hX (le_inf hX (hP.trans (inf_le_left.trans inf_le_right))))
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    rw [namedBadUnion_mem,← inf_assoc,inf_iSup_eq']
    apply iSup_le
    intro j
    let Θ := (Δ ⊓ (x ∈ᴮ X)) ⊓ ((j ∈ᴮ i) ⊓ (bSet.pair j x ∈ᴮ R))
    have hj := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hSub)))
      (show Θ ≤ j ∈ᴮ i from inf_le_right.trans inf_le_left)
    have hn : Θ ≤ (j ∈ᴮ i)ᶜ := (le_inf (inf_le_left.trans (inf_le_left.trans (hP.trans
      (inf_le_right.trans (iInf_le _ j))))) (le_inf hj (inf_le_right.trans inf_le_right))).trans bv_imp_elim
    exact (le_inf (inf_le_right.trans inf_le_left) hn).trans_eq inf_compl_eq_bot
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedEarliestTestLayer_mem,hc,namedRelationSection_mem]
    let Δ := Γ ⊓ (((x ∈ᴮ X) ⊓ ((x ∈ᴮ X) ⊓ (bSet.pair i x ∈ᴮ R))) ⊓ (x ∈ᴮ T)ᶜ)
    have hx : Δ ≤ x ∈ᴮ X := inf_le_right.trans (inf_le_left.trans inf_le_left)
    refine le_inf hx (le_inf (le_inf (inf_le_left.trans hi)
      (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))) ?_)
    apply le_iInf
    intro j
    rw [← deduction]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    let Θ := (Δ ⊓ ((j ∈ᴮ U) ⊓ (bSet.pair j x ∈ᴮ R))) ⊓ (j ∈ᴮ i)
    have hIn : Θ ≤ x ∈ᴮ T := by
      rw [namedBadUnion_mem]
      exact le_inf (inf_le_left.trans (inf_le_left.trans hx)) (le_iSup_of_le j
        (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right))))
    exact (le_inf hIn (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))).trans_eq inf_compl_eq_bot

/-- In the omega-one enumeration, each disjoint earliest layer is
measurable because its strict prefix is internally countable. -/
theorem omegaOne_namedEarliestTestLayer_sigma {Γ : B} {X S R i : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hi : Γ ≤ i ∈ᴮ omegaOne)
    (hSec : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ (namedRelationSection X R i ∈ᴮ S)) :
    Γ ≤ namedEarliestTestLayer X omegaOne R i ∈ᴮ S := by
  let U : bSet B := omegaOne
  have hOrd : Γ ≤ bSet.Ord U := bSet.check_Ord PSet.aleph_one_Ord
  have hSub : Γ ≤ i ⊆ᴮ U := (le_inf ((hOrd.trans inf_le_right).trans (iInf_le _ i)) hi).trans bv_imp_elim
  have hA : Γ ≤ namedRelationSection X R i ∈ᴮ S :=
    (le_inf (hSec.trans (iInf_le _ i)) hi).trans bv_imp_elim
  have hBefore : Γ ≤ namedBadUnion X i R ∈ᴮ S := by
    apply namedSectionUnion_sigma hS (bSet.injects_into_omega_of_mem_aleph_one_check hi)
    apply le_iInf
    intro j
    rw [← deduction]
    have hj : Γ ⊓ (j ∈ᴮ i) ≤ j ∈ᴮ U := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
    exact (le_inf (inf_le_left.trans (hSec.trans (iInf_le _ j))) hj).trans bv_imp_elim
  have hD := namedRelativeComplement_sigma hS (namedUnion₂_sigma hS (namedRelativeComplement_sigma hS hA) hBefore)
  exact bSet.mem_congr (bSet.bv_symm (namedEarliestTestLayer_eq_relative hi hSub)) bSet.bv_refl hD

#print axioms namedEarliestTestGraph_functional
#print axioms omegaOne_namedEarliestTestLayer_sigma

end A4CH
