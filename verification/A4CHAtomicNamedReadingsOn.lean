import A4CHAtomicBayesConflict

/-! A fixed atom may be named only on a Boolean subcondition. Restrict
the actual law readings on that condition, preserving every cut. -/

open Lattice A4Borel A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def NamedProbabilityCutReading.restrict {Γ Δ : B} {X S graph N : bSet B}
    (L : NamedProbabilityCutReading Γ X S graph N) (hΔ : Δ ≤ Γ) :
    NamedProbabilityCutReading Δ X S graph N := by
  let F := L.finite.on hΔ
  refine ⟨L.mass,F,F.toNamedCountablyAdditiveCutCharge ?_,?_,hΔ.trans L.one,?_⟩
  · intro D E hD hE hDisj
    exact L.countable.addCountable D E (hD.trans hΔ) hE hDisj
  · exact fun E => (inf_le_inf_right _ hΔ).trans (L.lookup E)
  · exact fun E => (inf_le_inf_right _ hΔ).trans (L.null_iff E)

theorem NamedRectangleProductLaw.restrict {Γ Δ : B} {σ τ : bSet B}
    {train test joint : bSet B → bSet B} (h : NamedRectangleProductLaw Γ σ τ train test joint) (hΔ : Δ ≤ Γ) :
    NamedRectangleProductLaw Δ σ τ train test joint :=
  fun _ _ => (inf_le_inf_right _ (inf_le_inf_right _ hΔ)).trans (h _ _)

#print axioms NamedProbabilityCutReading.restrict

end A4CH
