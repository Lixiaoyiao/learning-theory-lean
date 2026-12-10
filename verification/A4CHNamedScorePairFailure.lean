import A4CHNamedOmegaScoreTable
import A4CHNamedReferenceGraph

/-! Materialize the three incompatible high-score cases as measurable
named events. The two agreement differences and the conflicting overlap
are null under the actual reference graph. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The events of inconsistent high-score decisions on an agreement
cell and of two simultaneous highs on a distinct-label cell. -/
def namedScorePairFailure (Ceq Cne H₁ H₂ : bSet B) : bSet B :=
  namedUnion₂
    (namedUnion₂ (namedEventIntersection Ceq (namedRelativeComplement H₁ H₂))
      (namedEventIntersection Ceq (namedRelativeComplement H₂ H₁)))
    (namedEventIntersection Cne (namedEventIntersection H₁ H₂))

theorem namedScorePairFailure_mem (Ceq Cne H₁ H₂ z : bSet B) :
    (z ∈ᴮ namedScorePairFailure Ceq Cne H₁ H₂) =
      (((z ∈ᴮ Ceq) ⊓ ((z ∈ᴮ H₁) ⊓ (z ∈ᴮ H₂)ᶜ)) ⊔
        ((z ∈ᴮ Ceq) ⊓ ((z ∈ᴮ H₂) ⊓ (z ∈ᴮ H₁)ᶜ))) ⊔
        ((z ∈ᴮ Cne) ⊓ ((z ∈ᴮ H₁) ⊓ (z ∈ᴮ H₂))) := by
  simp only [namedScorePairFailure,namedUnion₂_mem,namedEventIntersection_mem,namedRelativeComplement_mem]

private theorem namedSigmaUnion₂_zero {G : B} {X σ U V : bSet B} {law : bSet B → bSet B}
    (hS : G ≤ sigmaFamilyValue X σ) (hL : NamedCountablyAdditiveCutCharge G σ law)
    (hU : G ≤ U ∈ᴮ σ) (hV : G ≤ V ∈ᴮ σ)
    (hU0 : G ≤ law U ⊆ᴮ checkedCut 0) (hV0 : G ≤ law V ⊆ᴮ checkedCut 0) :
    G ≤ law (namedUnion₂ U V) ⊆ᴮ checkedCut 0 := by
  let F (n : ℕ) := if n=0 then U else V
  have hF (n : ℕ) : G ≤ F n ∈ᴮ σ := by
    by_cases hn : n=0 <;> simp [F,hn,hU,hV]
  have hCover : G ≤ namedUnion₂ U V ⊆ᴮ namedIndexedUnion F := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedUnion₂_mem,namedIndexedUnion_mem]
    exact inf_le_right.trans (sup_le (le_iSup_of_le 0 (by simp [F])) (le_iSup_of_le 1 (by simp [F])))
  apply namedMass_null_of_countable_cover law le_rfl hS hL F (namedUnion₂_sigma hS hU hV) hF hCover
  intro i W hW _ hWF
  have h0 : G ≤ law (F i) ⊆ᴮ checkedCut 0 := by by_cases hi : i=0 <;> simp [F,hi,hU0,hV0]
  exact (le_inf (hL.mono_of_subset le_rfl hW (hF i) hWF) h0).trans bSet.subset_trans

/-- The actual incompatibility event for two constructed score supports
is null and measurable. The charge inputs are exactly the agreement and
conflict constraints at all measurable subevents of the two cells. -/
theorem namedScorePairFailure_null {G : B} {X σ graph nulls Ceq Cne : bSet B}
    {C₁ C₂ : bSet B → bSet B} {θ : ℚ}
    (L : NamedProbabilityCutReading G X σ graph nulls)
    (H₁ : NamedStrictScoreLayers G X σ C₁ L.mass θ)
    (H₂ : NamedStrictScoreLayers G X σ C₂ L.mass θ)
    (hC₁ : NamedBoundedCutCharge G σ C₁) (hC₂ : NamedBoundedCutCharge G σ C₂)
    (hθ : 1/2 ≤ θ) (hθ₁ : θ < 1) (hEq : G ≤ Ceq ∈ᴮ σ) (hNe : G ≤ Cne ∈ᴮ σ)
    (hAgree : ∀ U : bSet B, G ≤ U ∈ᴮ σ → G ≤ U ⊆ᴮ Ceq → G ≤ C₁ U =ᴮ C₂ U)
    (hBudget : ∀ U : bSet B, G ≤ U ∈ᴮ σ → G ≤ U ⊆ᴮ Cne →
      G ≤ addCut (C₁ U) (C₂ U) ⊆ᴮ L.mass U) :
    G ≤ namedScorePairFailure Ceq Cne H₁.support H₂.support ∈ᴮ σ ∧
    G ≤ namedScorePairFailure Ceq Cne H₁.support H₂.support ∈ᴮ nulls := by
  let law := L.mass
  have hS := L.finite.sigma
  have hL := L.countable
  have hθ₀ : 0 < θ := by linarith
  have hs₁ := H₁.support_measurable hS
  have hs₂ := H₂.support_measurable hS
  let E₁ := namedEventIntersection Ceq (namedRelativeComplement H₁.support H₂.support)
  let E₂ := namedEventIntersection Ceq (namedRelativeComplement H₂.support H₁.support)
  let E₃ := namedEventIntersection Cne (namedEventIntersection H₁.support H₂.support)
  have hE₁ : G ≤ E₁ ∈ᴮ σ := namedEventIntersection_sigma hS hEq (namedEventDifference_sigma hS hs₁ hs₂)
  have hE₂ : G ≤ E₂ ∈ᴮ σ := namedEventIntersection_sigma hS hEq (namedEventDifference_sigma hS hs₂ hs₁)
  have hE₃ : G ≤ E₃ ∈ᴮ σ := namedEventIntersection_sigma hS hNe (namedEventIntersection_sigma hS hs₁ hs₂)
  have eSub {A D : bSet B} : G ≤ namedEventIntersection A D ⊆ᴮ A := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedEventIntersection_mem]
    exact inf_le_right.trans inf_le_left
  have dSub {A U V : bSet B} : G ≤ namedEventIntersection A (namedRelativeComplement U V) ⊆ᴮ U := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedEventIntersection_mem,namedRelativeComplement_mem]
    exact inf_le_right.trans (inf_le_right.trans inf_le_left)
  have dCSub {A U V : bSet B} (hU : G ≤ U ∈ᴮ σ) :
      G ≤ namedEventIntersection A (namedRelativeComplement U V) ⊆ᴮ namedRelativeComplement X V := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedEventIntersection_mem,namedRelativeComplement_mem,namedRelativeComplement_mem]
    exact le_inf (bSet.mem_of_mem_subset (inf_le_left.trans (sigmaEvent_subset hS hU))
      (inf_le_right.trans (inf_le_right.trans inf_le_left)))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))
  have e₁Zero : G ≤ law E₁ ⊆ᴮ checkedCut 0 := by
    apply namedStrictScore_agreement_difference_null H₁ H₂ le_rfl hS hL hC₂ hθ₀ hθ₁ hE₁ dSub (dCSub hs₁)
    intro V hV hVE
    exact hAgree V hV ((le_inf hVE eSub).trans bSet.subset_trans)
  have e₂Zero : G ≤ law E₂ ⊆ᴮ checkedCut 0 := by
    apply namedStrictScore_agreement_difference_null H₂ H₁ le_rfl hS hL hC₁ hθ₀ hθ₁ hE₂ dSub (dCSub hs₂)
    intro V hV hVE
    exact bSet.bv_symm (hAgree V hV ((le_inf hVE eSub).trans bSet.subset_trans))
  have e₃Zero : G ≤ law E₃ ⊆ᴮ checkedCut 0 := by
    have hSub₁ : G ≤ E₃ ⊆ᴮ H₁.support := by
      apply namedEvent_subset_of_mem
      intro z
      simp only [E₃,namedEventIntersection_mem]
      exact inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hSub₂ : G ≤ E₃ ⊆ᴮ H₂.support := by
      apply namedEvent_subset_of_mem
      intro z
      simp only [E₃,namedEventIntersection_mem]
      exact inf_le_right.trans (inf_le_right.trans inf_le_right)
    exact namedStrictScore_conflicting_overlap_null H₁ H₂ le_rfl hS hL hθ hθ₁ hE₃ hSub₁ hSub₂
      (fun V hV hVE => hBudget V hV ((le_inf hVE eSub).trans bSet.subset_trans))
  let W := namedScorePairFailure Ceq Cne H₁.support H₂.support
  have hW : G ≤ W ∈ᴮ σ := namedUnion₂_sigma hS (namedUnion₂_sigma hS hE₁ hE₂) hE₃
  have hWt : G ≤ law W ⊆ᴮ checkedCut 0 :=
    namedSigmaUnion₂_zero hS hL (namedUnion₂_sigma hS hE₁ hE₂) hE₃
      (namedSigmaUnion₂_zero hS hL hE₁ hE₂ e₁Zero e₂Zero) e₃Zero
  have hW0 : G ≤ law W =ᴮ checkedCut 0 :=
    bSet.subset_ext hWt ((le_inf le_rfl hW).trans (hL.nonnegative W))
  exact ⟨hW,(le_inf (le_inf le_rfl hW) hW0).trans (le_bihimp_iff.mp (L.null_iff W)).2⟩

#print axioms namedScorePairFailure_null
end A4CH

