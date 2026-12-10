import A4CHNamedSigmaOps

/-! Actual named event intersections and differences in a model sigma
algebra. These operations preserve the Boolean membership identities. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedEvent_subset_of_mem {G : B} {U V : bSet B}
    (h : ∀ z : bSet B, G ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ V) :
    G ≤ U ⊆ᴮ V := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction]
  exact h z

theorem namedEvent_eq_of_mem {G : B} {U V : bSet B}
    (h : ∀ z : bSet B, G ⊓ (z ∈ᴮ U) = G ⊓ (z ∈ᴮ V)) :
    G ≤ U =ᴮ V :=
  bSet.subset_ext (namedEvent_subset_of_mem fun z => (h z).le.trans inf_le_right)
    (namedEvent_subset_of_mem fun z => (h z).ge.trans inf_le_right)

theorem sigmaEvent_subset {G : B} {X σ U : bSet B}
    (hS : G ≤ sigmaFamilyValue X σ) (hU : G ≤ U ∈ᴮ σ) :
    G ≤ U ⊆ᴮ X :=
  bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset
    (hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))) hU)

/-- An actual name for the intersection of two named events. -/
def namedEventIntersection (U V : bSet B) : bSet B :=
  bSet.subset.mk (u := U) (fun k => U.func k ∈ᴮ V)

theorem namedEventIntersection_mem (U V z : bSet B) :
    (z ∈ᴮ namedEventIntersection U V) = ((z ∈ᴮ U) ⊓ (z ∈ᴮ V)) :=
  comprehension_mem_value U _ bSet.B_ext_mem_left z

theorem namedEventIntersection_sigma {G : B} {X σ U V : bSet B}
    (hS : G ≤ sigmaFamilyValue X σ) (hU : G ≤ U ∈ᴮ σ) (hV : G ≤ V ∈ᴮ σ) :
    G ≤ namedEventIntersection U V ∈ᴮ σ := by
  let N := namedRelativeComplement X
  let W := N (namedUnion₂ (N U) (N V))
  have hW := namedRelativeComplement_sigma hS (namedUnion₂_sigma hS
    (namedRelativeComplement_sigma hS hU) (namedRelativeComplement_sigma hS hV))
  have he : G ≤ namedEventIntersection U V =ᴮ W := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedEventIntersection_mem]
    unfold W N
    rw [namedRelativeComplement_mem,namedUnion₂_mem,namedRelativeComplement_mem,namedRelativeComplement_mem,
      compl_sup,compl_inf,compl_inf,compl_compl,compl_compl]
    let a := z ∈ᴮ X
    let b := z ∈ᴮ U
    let c := z ∈ᴮ V
    change G ⊓ (b ⊓ c) = G ⊓ (a ⊓ ((aᶜ ⊔ b) ⊓ (aᶜ ⊔ c)))
    have ha : G ⊓ (b ⊓ c) ≤ a := bSet.mem_of_mem_subset
      (inf_le_left.trans (sigmaEvent_subset hS hU)) (inf_le_right.trans inf_le_left)
    rw [← sup_inf_left,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
    calc
      _ = (G ⊓ (b ⊓ c)) ⊓ a := (inf_eq_left.mpr ha).symm
      _ = _ := by ac_rfl
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hW

/-- A relative difference of two measurable events is measurable. -/
theorem namedEventDifference_sigma {G : B} {X σ U V : bSet B}
    (hS : G ≤ sigmaFamilyValue X σ) (hU : G ≤ U ∈ᴮ σ) (hV : G ≤ V ∈ᴮ σ) :
    G ≤ namedRelativeComplement U V ∈ᴮ σ := by
  let N := namedRelativeComplement X V
  have hN : G ≤ N ∈ᴮ σ := namedRelativeComplement_sigma hS hV
  have he : G ≤ namedRelativeComplement U V =ᴮ namedEventIntersection U N := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedRelativeComplement_mem,namedEventIntersection_mem]
    unfold N
    rw [namedRelativeComplement_mem]
    have hh : G ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ X :=
      bSet.mem_of_mem_subset (inf_le_left.trans (sigmaEvent_subset hS hU)) inf_le_right
    calc
      _ = (G ⊓ (z ∈ᴮ U)) ⊓ (z ∈ᴮ V)ᶜ := (inf_assoc _ _ _).symm
      _ = ((G ⊓ (z ∈ᴮ U)) ⊓ (z ∈ᴮ X)) ⊓ (z ∈ᴮ V)ᶜ := by rw [inf_eq_left.mpr hh]
      _ = _ := by ac_rfl
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (namedEventIntersection_sigma hS hU hN)

theorem namedEventDifference_disjoint (G : B) (U V : bSet B) :
    G ≤ namedDisjointValue (namedRelativeComplement U V) V := by
  unfold namedDisjointValue
  apply le_iInf
  intro z
  rw [← deduction,namedRelativeComplement_mem]
  exact (le_inf (inf_le_right.trans inf_le_right) (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans
    inf_compl_eq_bot.le

theorem namedEventDifference_union_of_subset {G : B} {U V : bSet B} (hV : G ≤ V ⊆ᴮ U) :
    G ≤ namedUnion₂ (namedRelativeComplement U V) V =ᴮ U := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedUnion₂_mem,namedRelativeComplement_mem,inf_sup_left,← inf_assoc]
  have hzu : G ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ U :=
    bSet.mem_of_mem_subset (inf_le_left.trans hV) inf_le_right
  have he : G ⊓ (z ∈ᴮ V) = (G ⊓ (z ∈ᴮ U)) ⊓ (z ∈ᴮ V) := by
    rw [inf_right_comm,inf_eq_left.mpr hzu]
  rw [he,← inf_sup_left,compl_sup_eq_top,inf_top_eq]

#print axioms namedEventDifference_sigma

end A4CH

