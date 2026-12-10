import A4CHNamedStrictScoreSupport
import A4CHNamedScoreNull
import A4CHNamedFailureMassBound

/-! Coherence of actual strict high-score events on agreement cells and
mutual exclusion on distinct-label cells. Both null conclusions are exact
named probability-cut consequences of the local charge constraints. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- On any named agreement subevent, one strict support's extra region
relative to the other strict support has zero reference mass. -/
theorem namedStrictScore_agreement_difference_null {G D : B} {X σ U : bSet B}
    {C₁ C₂ law : bSet B → bSet B} {θ : ℚ}
    (H₁ : NamedStrictScoreLayers G X σ C₁ law θ) (H₂ : NamedStrictScoreLayers G X σ C₂ law θ)
    (hDG : D ≤ G) (hS : G ≤ sigmaFamilyValue X σ) (hL : NamedCountablyAdditiveCutCharge G σ law)
    (hC₂ : NamedBoundedCutCharge G σ C₂) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hU : D ≤ U ∈ᴮ σ) (hU₁ : D ≤ U ⊆ᴮ H₁.support)
    (hU₂ : D ≤ U ⊆ᴮ namedRelativeComplement X H₂.support)
    (hAgree : ∀ V : bSet B, D ≤ V ∈ᴮ σ → D ≤ V ⊆ᴮ U → D ≤ C₁ V =ᴮ C₂ V) :
    D ≤ law U ⊆ᴮ checkedCut 0 := by
  apply namedMass_null_of_countable_cover law hDG hS hL H₁.layer hU
    (fun n => hDG.trans (H₁.measurable n)) hU₁
  intro n V hV hVU hV₁
  let t := namedScoreThreshold θ n
  have ht : θ < t := namedScoreThreshold_gt hθ₁ n
  have hCtx : D ≤ G ⊓ (V ∈ᴮ σ) := le_inf hDG hV
  have hHi : D ≤ scaleCut t (law V) ⊆ᴮ C₁ V := (le_inf hCtx hV₁).trans (H₁.positive n V)
  have hHi' : D ≤ scaleCut t (law V) ⊆ᴮ C₂ V :=
    bSet.bv_rw'' (hAgree V hV hVU) hHi bSet.B_ext_subset_right
  have hV₂ : D ≤ V ⊆ᴮ namedRelativeComplement X H₂.support :=
    (le_inf hVU hU₂).trans bSet.subset_trans
  have hLo : D ≤ C₂ V ⊆ᴮ scaleCut θ (law V) :=
    (le_inf hCtx hV₂).trans (H₂.negative_on_complement hC₂ hL.toNamedBoundedCutCharge hθ hθ₁ V)
  exact namedMass_zero_of_scale_gap hθ ht (hCtx.trans (hL.typed V)) (hCtx.trans (hL.nonnegative V))
    (hCtx.trans (hL.bounded V)) ((le_inf hHi' hLo).trans bSet.subset_trans)

/-- On a named distinct-label subevent the combined charge is at most
the reference law. Two strict high scores at a threshold of at least one half then
imply zero reference mass for their overlap. -/
theorem namedStrictScore_conflicting_overlap_null {G D : B} {X σ U : bSet B}
    {C₁ C₂ law : bSet B → bSet B} {θ : ℚ}
    (H₁ : NamedStrictScoreLayers G X σ C₁ law θ) (H₂ : NamedStrictScoreLayers G X σ C₂ law θ)
    (hDG : D ≤ G) (hS : G ≤ sigmaFamilyValue X σ) (hL : NamedCountablyAdditiveCutCharge G σ law)
    (hθ : 1/2 ≤ θ) (hθ₁ : θ < 1)
    (hU : D ≤ U ∈ᴮ σ) (hU₁ : D ≤ U ⊆ᴮ H₁.support) (hU₂ : D ≤ U ⊆ᴮ H₂.support)
    (hBudget : ∀ V : bSet B, D ≤ V ∈ᴮ σ → D ≤ V ⊆ᴮ U → D ≤ addCut (C₁ V) (C₂ V) ⊆ᴮ law V) :
    D ≤ law U ⊆ᴮ checkedCut 0 := by
  apply namedMass_null_of_countable_cover law hDG hS hL H₁.layer hU
    (fun n => hDG.trans (H₁.measurable n)) hU₁
  intro n V hV hVU hV₁
  have hV₂ : D ≤ V ⊆ᴮ H₂.support := (le_inf hVU hU₂).trans bSet.subset_trans
  apply namedMass_null_of_countable_cover law hDG hS hL H₂.layer hV
    (fun m => hDG.trans (H₂.measurable m)) hV₂
  intro m W hW hWV hW₂
  have hW₁ : D ≤ W ⊆ᴮ H₁.layer n := (le_inf hWV hV₁).trans bSet.subset_trans
  have hWU : D ≤ W ⊆ᴮ U := (le_inf hWV hVU).trans bSet.subset_trans
  have hCtx : D ≤ G ⊓ (W ∈ᴮ σ) := le_inf hDG hW
  let s := namedScoreThreshold θ n
  let t := namedScoreThreshold θ m
  have hs : θ < s := namedScoreThreshold_gt hθ₁ n
  have ht : θ < t := namedScoreThreshold_gt hθ₁ m
  have hsum : 1 < s+t := by linarith
  have hTyped := hCtx.trans (hL.typed W)
  have hScale := scaleCut_add_scalar s t (by linarith) (by linarith) hTyped
  have h₁ : D ≤ scaleCut s (law W) ⊆ᴮ C₁ W := (le_inf hCtx hW₁).trans (H₁.positive n W)
  have h₂ : D ≤ scaleCut t (law W) ⊆ᴮ C₂ W := (le_inf hCtx hW₂).trans (H₂.positive m W)
  have hHi : D ≤ scaleCut (s+t) (law W) ⊆ᴮ addCut (C₁ W) (C₂ W) :=
    bSet.bv_rw'' (ϕ := fun C => C ⊆ᴮ addCut (C₁ W) (C₂ W))
      (bSet.bv_symm hScale) (addCut_subset_mono h₁ h₂) bSet.B_ext_subset_left
  have hBound : D ≤ scaleCut (s+t) (law W) ⊆ᴮ law W :=
    (le_inf hHi (hBudget W hW hWU)).trans bSet.subset_trans
  have hGap : D ≤ scaleCut (s+t) (law W) ⊆ᴮ scaleCut 1 (law W) :=
    bSet.bv_rw'' (bSet.bv_symm (scaleCut_one hTyped)) hBound bSet.B_ext_subset_right
  exact namedMass_zero_of_scale_gap zero_lt_one hsum hTyped
    (hCtx.trans (hL.nonnegative W)) (hCtx.trans (hL.bounded W)) hGap

/-- The complement of the constructed strict support has the actual
named risk bound supplied by the total success charge. -/
theorem NamedStrictScoreLayers.failure_mass_le {G : B} {X σ : bSet B}
    {charge law : bSet B → bSet B} {θ c : ℚ}
    (H : NamedStrictScoreLayers G X σ charge law θ) (hS : G ≤ sigmaFamilyValue X σ)
    (hC : NamedBoundedCutCharge G σ charge) (hL : NamedBoundedCutCharge G σ law)
    (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hDom : ∀ U : bSet B, G ⊓ (U ∈ᴮ σ) ≤ charge U ⊆ᴮ law U)
    (hLawTotal : G ≤ law X =ᴮ checkedCut 1) (hTotal : G ≤ checkedCut c ⊆ᴮ charge X) :
    G ≤ law (namedRelativeComplement X H.support) ⊆ᴮ checkedCut ((1-c)/(1-θ)) := by
  let F := namedRelativeComplement X H.support
  have hH := H.support_measurable hS
  have hF : G ≤ F ∈ᴮ σ := namedRelativeComplement_sigma hS hH
  have hSplit := namedEventDifference_union_of_subset (sigmaEvent_subset hS hH)
  have hDis := namedEventDifference_disjoint G X H.support
  have hFineq : G ≤ charge F ⊆ᴮ scaleCut θ (law F) :=
    (le_inf (le_inf le_rfl hF) bSet.subset_self).trans (H.negative_on_complement hC hL hθ hθ₁ F)
  exact namedFailureMass_le_checked_of_dominated_charge hθ hθ₁ ((le_inf le_rfl hF).trans (hL.typed F))
    (bSet.bv_trans (hL.add_of_union le_rfl hF hH hDis hSplit) hLawTotal)
    (hC.add_of_union le_rfl hF hH hDis hSplit) hFineq ((le_inf le_rfl hH).trans (hDom _)) hTotal

#print axioms namedStrictScore_agreement_difference_null
#print axioms namedStrictScore_conflicting_overlap_null
#print axioms NamedStrictScoreLayers.failure_mass_le
end A4CH

