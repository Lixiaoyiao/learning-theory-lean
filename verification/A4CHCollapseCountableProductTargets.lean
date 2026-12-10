import A4CHCollapseMeasurableTargets
import A4CHNamedCountableProductBorel

/-! Enumerate actual measurable concepts between countably generated
named Borel spaces in the genuine CH collapse. -/

open A4Borel Lattice collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

theorem collapse_checked_targets_of_countably_generated_concepts {G : 𝔹_collapse}
    {S X GS GX gS gX H : bSet 𝔹_collapse}
    (hSub : G ≤ H ⊆ᴮ namedBorelConcepts S X GS GX)
    (hNonempty : G ≤ bSet.exists_mem H)
    (hS : G ≤ bSet.is_func' bSet.omega (bSet.bv_powerset S) gS)
    (hX : G ≤ bSet.is_func' bSet.omega (bSet.bv_powerset X) gX)
    (hGS : G ≤ GS ⊆ᴮ bSet.image bSet.omega (bSet.bv_powerset S) gS)
    (hGX : G ≤ GX ⊆ᴮ bSet.image bSet.omega (bSet.bv_powerset X) gX)
    (C : ℕ → bSet 𝔹_collapse)
    (hC : ∀ n, G ≤ C n ∈ᴮ generatedBorelName X GX)
    (hSep : ∀ y z : bSet 𝔹_collapse, ((G ⊓ (y ∈ᴮ X)) ⊓ (z ∈ᴮ X)) ⊓
      (⨅ n : ℕ, biimp (y ∈ᴮ C n) (z ∈ᴮ C n)) ≤ y =ᴮ z) :
    ∃ t : (omegaOne : bSet 𝔹_collapse).type → bSet 𝔹_collapse,
      (∀ i, G ≤ t i ∈ᴮ H) ∧
      ∀ u : bSet 𝔹_collapse, G ⊓ (u ∈ᴮ H) ≤ ⨆ i, u =ᴮ t i := by
  obtain ⟨g,hFn,hCode⟩ := exists_namedCountableProductBorel_graph hS hX hGS hGX
  exact collapse_checked_targets_of_measurable_concepts hSub hNonempty C hC hSep hFn hCode

#print axioms collapse_checked_targets_of_countably_generated_concepts

end A4CH
