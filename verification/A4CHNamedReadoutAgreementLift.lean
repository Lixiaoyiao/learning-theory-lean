import A4CHNamedJointReadout
import A4CHNamedBorelTargetAgreement
import A4CHNamedProductSections

/-! Training-only or test-only readouts retain their original equality
event as a literal product rectangle after lifting to a full path. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem product_pair_mem (s x A C : bSet B) :
    (bSet.pair s x ∈ᴮ bSet.prod A C) = (s ∈ᴮ A) ⊓ (x ∈ᴮ C) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

set_option maxHeartbeats 1150000 in
private theorem readoutAgreement_pair {G : B} (flag : Bool) {T S X Y g a b s x : bSet B}
    (ha : G ≤ a ∈ᴮ T) (hb : G ≤ b ∈ᴮ T)
    (hg : G ≤ bSet.is_function (bSet.prod T (if flag then S else X)) Y g) :
    let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
    D ⊓ (bSet.pair s x ∈ᴮ graphAgreementEvent (bSet.prod S X) (namedJointReadoutGraph flag T S X Y g) a b) =
      D ⊓ ((if flag then s else x) ∈ᴮ graphAgreementEvent (if flag then S else X) g a b) := by
  let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
  let w := if flag then s else x
  have hD : D ≤ G := inf_le_left.trans inf_le_left
  have hS : D ≤ s ∈ᴮ S := inf_le_left.trans inf_le_right
  have hX : D ≤ x ∈ᴮ X := inf_le_right
  have hz : D ≤ bSet.pair s x ∈ᴮ bSet.prod S X := bSet.prod_mem hS hX
  have hw : D ≤ w ∈ᴮ (if flag then S else X) := by
    cases flag
    · exact hX
    · exact hS
  change D ⊓ (bSet.pair s x ∈ᴮ graphAgreementEvent (bSet.prod S X) (namedJointReadoutGraph flag T S X Y g) a b) =
    D ⊓ (w ∈ᴮ graphAgreementEvent (if flag then S else X) g a b)
  rw [graphAgreementEvent_mem,graphAgreementEvent_mem,← inf_assoc,← inf_assoc,inf_eq_left.mpr hz,inf_eq_left.mpr hw]
  simp only [graphAgreementValue,inf_iSup_eq',namedJointReadoutGraph_lookup]
  apply iSup_congr
  intro y
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · have hy : D ⊓ ((bSet.pair (bSet.pair a w) y ∈ᴮ g) ⊓ (bSet.pair (bSet.pair b w) y ∈ᴮ g)) ≤ y ∈ᴮ Y :=
      bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset
        (inf_le_left.trans (hD.trans (bSet.subset_prod_of_is_function hg))) (inf_le_right.trans inf_le_left))
    have hZ t (ht : G ≤ t ∈ᴮ T) : D ≤ bSet.pair t (bSet.pair s x) ∈ᴮ bSet.prod T (bSet.prod S X) :=
      bSet.prod_mem (hD.trans ht) hz
    exact le_inf inf_le_left (le_inf
      (le_inf (le_inf (inf_le_left.trans (hZ a ha)) hy) (inf_le_right.trans inf_le_left))
      (le_inf (le_inf (inf_le_left.trans (hZ b hb)) hy) (inf_le_right.trans inf_le_right)))

set_option maxHeartbeats 1000000 in
theorem namedJointReadoutAgreement_eq_rectangle {G : B} (flag : Bool) {T S X Y g a b : bSet B}
    (ha : G ≤ a ∈ᴮ T) (hb : G ≤ b ∈ᴮ T)
    (hg : G ≤ bSet.is_function (bSet.prod T (if flag then S else X)) Y g) :
    let E := graphAgreementEvent (if flag then S else X) g a b
    G ≤ graphAgreementEvent (bSet.prod S X) (namedJointReadoutGraph flag T S X Y g) a b =ᴮ
      (if flag then bSet.prod E X else bSet.prod S E) := by
  let Z := bSet.prod S X
  let P := graphAgreementEvent Z (namedJointReadoutGraph flag T S X Y g) a b
  let E := graphAgreementEvent (if flag then S else X) g a b
  let Q := if flag then bSet.prod E X else bSet.prod S E
  have hP : G ≤ P ⊆ᴮ Z := bSet.subset.mk_subset
  have hQ : G ≤ Q ⊆ᴮ Z := by
    cases flag
    · exact bSet.prod_subset_right bSet.subset.mk_subset
    · exact bSet.prod_subset_left bSet.subset.mk_subset
  have hPair (s x : bSet B) :
      let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
      D ⊓ (bSet.pair s x ∈ᴮ P) = D ⊓ (bSet.pair s x ∈ᴮ Q) := by
    let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
    change D ⊓ (bSet.pair s x ∈ᴮ P) = D ⊓ (bSet.pair s x ∈ᴮ Q)
    rw [readoutAgreement_pair flag ha hb hg]
    cases flag
    · change D ⊓ (x ∈ᴮ E) = D ⊓ (bSet.pair s x ∈ᴮ bSet.prod S E)
      rw [product_pair_mem,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans inf_le_right : D ≤ s ∈ᴮ S)]
    · change D ⊓ (s ∈ᴮ E) = D ⊓ (bSet.pair s x ∈ᴮ bSet.prod E X)
      rw [product_pair_mem,← inf_assoc,inf_right_comm D (s ∈ᴮ E),inf_eq_left.mpr (inf_le_right : D ≤ x ∈ᴮ X)]
  have step {U V : bSet B} (hU : G ≤ U ⊆ᴮ Z)
      (hAt : ∀ s x : bSet B, let D := (G ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)
        D ⊓ (bSet.pair s x ∈ᴮ U) = D ⊓ (bSet.pair s x ∈ᴮ V)) : G ≤ U ⊆ᴮ V := by
    apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ U)
    have hz : D ≤ z ∈ᴮ Z := bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp hz
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      (((le_inf (le_inf (le_inf inf_le_left hs) hx) (bSet.mem_congr he bSet.bv_refl inf_le_right)).trans_eq
        (hAt s x)).trans inf_le_right)
  exact bSet.subset_ext (step hP hPair) (step hQ (fun s x => (hPair s x).symm))

#print axioms namedJointReadoutAgreement_eq_rectangle

end A4CH
