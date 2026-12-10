import A4CHNamedHahnEventOps
import A4CHNamedHahnVariation
import A4CHNamedCutSlack
import A4CHNamedCutAlgebra

/-! An actual internal approximate Hahn split for bounded finite charges. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- A bounded, finitely additive charge taking actual rounded mass-cut
values on the named event algebra. -/
structure NamedBoundedCutCharge (G : B) (σ : bSet B) (charge : bSet B → bSet B) : Prop where
  typed : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ charge U ∈ᴮ roundedCutCarrier B
  nonnegative : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ checkedCut 0 ⊆ᴮ charge U
  bounded : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ charge U ⊆ᴮ checkedCut 1
  ext : ∀ U V : bSet B, G ⊓ (U =ᴮ V) ≤ charge U =ᴮ charge V
  add : ∀ U V : bSet B, G ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ namedDisjointValue U V ≤
    addCut (charge U) (charge V) =ᴮ charge (namedUnion₂ U V)

namespace NamedBoundedCutCharge

theorem add_of_union {G D : B} {σ U V W : bSet B} {charge : bSet B → bSet B}
    (h : NamedBoundedCutCharge G σ charge) (hDG : D ≤ G)
    (hU : D ≤ U ∈ᴮ σ) (hV : D ≤ V ∈ᴮ σ) (hDisj : D ≤ namedDisjointValue U V)
    (hUnion : D ≤ namedUnion₂ U V =ᴮ W) :
    D ≤ addCut (charge U) (charge V) =ᴮ charge W :=
  bSet.bv_trans ((le_inf (le_inf hDG (le_inf hU hV)) hDisj).trans (h.add U V))
    ((le_inf hDG hUnion).trans (h.ext _ _))

end NamedBoundedCutCharge

/-- A genuine named measurable event gives the two approximate Hahn
inequalities on every named measurable subset and disjoint event. -/
theorem exists_named_approximate_hahn_event {G : B} {X σ : bSet B}
    (charge law : bSet B → bSet B) (θ ε : ℚ)
    (hS : G ≤ sigmaFamilyValue X σ)
    (hC : NamedBoundedCutCharge G σ charge) (hL : NamedBoundedCutCharge G σ law)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hε : 0 < ε) :
    ∃ H : bSet B, G ≤ H ∈ᴮ σ ∧ ∀ U : bSet B,
      NamedCutSlackLE ((G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ H)) (scaleCut θ (law U)) (charge U) ε ∧
      NamedCutSlackLE ((G ⊓ (U ∈ᴮ σ)) ⊓ namedDisjointValue H U) (charge U) (scaleCut θ (law U)) ε := by
  let ref (U : bSet B) := scaleCut θ (law U)
  let above (U : bSet B) (q : ℚ) : B := namedDifferenceAbove (charge U) (ref U) q
  have hNonempty : G ≤ ⨆ U : bSet B, U ∈ᴮ σ :=
    le_iSup_of_le (∅ : bSet B) (hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  obtain ⟨H,hH,hNear⟩ := exists_named_approximate_signed_mass_maximizer G σ charge law θ ε hθ hθ₁ hε
    hNonempty hC.nonnegative hC.bounded hL.nonnegative hL.bounded hC.ext hL.ext
  change G ≤ ⨆ q : ℚ, above H q ⊓ (namedMassSupAbove σ above (q+ε))ᶜ at hNear
  have hRef {D : B} {U V W : bSet B} (hDG : D ≤ G) (hU : D ≤ U ∈ᴮ σ) (hV : D ≤ V ∈ᴮ σ)
      (hDisj : D ≤ namedDisjointValue U V) (hUnion : D ≤ namedUnion₂ U V =ᴮ W) :
      D ≤ addCut (ref U) (ref V) =ᴮ ref W :=
    bSet.bv_trans (bSet.bv_symm (le_top.trans (scaleCut_add_positive θ hθ _ _)))
      (scaleCut_congr θ (hL.add_of_union hDG hU hV hDisj hUnion))
  refine ⟨H,hH,fun U => ⟨?_,?_⟩⟩
  · let D := (G ⊓ (U ∈ᴮ σ)) ⊓ (U ⊆ᴮ H)
    have hDG : D ≤ G := inf_le_left.trans inf_le_left
    have hDU : D ≤ U ∈ᴮ σ := inf_le_left.trans inf_le_right
    let Z := namedRelativeComplement H U
    have hZ : D ≤ Z ∈ᴮ σ := namedEventDifference_sigma (hDG.trans hS) (hDG.trans hH) hDU
    have hDisj : D ≤ namedDisjointValue Z U := namedEventDifference_disjoint D H U
    have hUnion : D ≤ namedUnion₂ Z U =ᴮ H :=
      namedEventDifference_union_of_subset inf_le_right
    have hQ := hC.add_of_union hDG hZ hDU hDisj hUnion
    have hR := hRef hDG hZ hDU hDisj hUnion
    have hNr : D ≤ ref U ∈ᴮ roundedCutCarrier B := scaleCut_typed θ ((le_inf hDG hDU).trans (hL.typed U))
    apply namedCutSlackLE_of_not_differenceAbove hNr
    apply named_approximate_mass_maximizer_no_large_change (hDG.trans hNear) hZ
    intro q
    exact namedDifferenceAbove_remove_of_eq q ε hQ hR ((le_inf hDG hZ).trans (hC.typed Z))
      (scaleCut_typed θ ((le_inf hDG hZ).trans (hL.typed Z))) ((le_inf hDG hDU).trans (hC.typed U))
  · let D := (G ⊓ (U ∈ᴮ σ)) ⊓ namedDisjointValue H U
    have hDG : D ≤ G := inf_le_left.trans inf_le_left
    have hDU : D ≤ U ∈ᴮ σ := inf_le_left.trans inf_le_right
    have hDH : D ≤ H ∈ᴮ σ := hDG.trans hH
    let Z := namedUnion₂ H U
    have hZ : D ≤ Z ∈ᴮ σ := namedUnion₂_sigma (hDG.trans hS) hDH hDU
    have hQ := hC.add_of_union hDG hDH hDU inf_le_right (show D ≤ Z =ᴮ Z from bSet.bv_refl)
    have hR := hRef hDG hDH hDU inf_le_right (show D ≤ Z =ᴮ Z from bSet.bv_refl)
    apply namedCutSlackLE_of_not_differenceAbove ((le_inf hDG hDU).trans (hC.typed U))
    apply named_approximate_mass_maximizer_no_large_change (hDG.trans hNear) hZ
    intro q
    exact namedDifferenceAbove_add_of_eq q ε hQ hR (scaleCut_typed θ ((le_inf hDG hDH).trans (hL.typed H)))
      (scaleCut_typed θ ((le_inf hDG hDU).trans (hL.typed U)))

#print axioms exists_named_approximate_hahn_event

end A4CH

