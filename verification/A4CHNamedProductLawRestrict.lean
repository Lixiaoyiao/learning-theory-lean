import A4CHNamedIidMeasureGraph
import A4CHNamedProductFubini

/-! Transfer the genuine rectangle law to smaller measurable families
when the two marginal readings agree on the retained events. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
theorem namedRectangleProductLaw_restrict_values {Γ : B} {σ τ σ' τ' : bSet B}
    {train test tr te joint : bSet B → bSet B}
    (h : NamedRectangleProductLaw Γ σ τ train test joint)
    (hTrain : Γ ≤ σ' ⊆ᴮ σ) (hTest : Γ ≤ τ' ⊆ᴮ τ)
    (hM : ∀ U, Γ ⊓ (U ∈ᴮ σ') ≤ tr U =ᴮ train U)
    (hN : ∀ V, Γ ⊓ (V ∈ᴮ τ') ≤ te V =ᴮ test V) :
    NamedRectangleProductLaw Γ σ' τ' tr te joint := by
  intro U V
  let D := (Γ ⊓ (U ∈ᴮ σ')) ⊓ (V ∈ᴮ τ')
  have hDG : D ≤ Γ := inf_le_left.trans inf_le_left
  have hu : D ≤ U ∈ᴮ σ := bSet.mem_of_mem_subset (hDG.trans hTrain) (inf_le_left.trans inf_le_right)
  have hv : D ≤ V ∈ᴮ τ := bSet.mem_of_mem_subset (hDG.trans hTest) inf_le_right
  have he : D ≤ joint (bSet.prod U V) =ᴮ nonnegativeMulCut (train U) (test V) :=
    (le_inf (le_inf hDG hu) hv).trans (h U V)
  exact bSet.bv_trans he (nonnegativeMulCut_congr_on
    (bSet.bv_symm (inf_le_left.trans (hM U))) (bSet.bv_symm ((le_inf hDG inf_le_right).trans (hN V))))

#print axioms namedRectangleProductLaw_restrict_values

end A4CH
