import A4CHOmegaOneUncountableInjection
import A4CHCollapseInputEmbedding

/-! The actual CH collapse supplies an injective named fallback graph
from any real-coded input carrier to any internally uncountable label
carrier, locally on the given Boolean condition. -/

open Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
open collapse_algebra

private theorem bSet_injectiveFunction_graph_ext {B : Type} [NontrivialCompleteBooleanAlgebra B]
    (X Y : bSet B) : bSet.B_ext (bSet.is_injective_function X Y) := by
  apply bSet.B_ext_inf bSet.B_ext_is_function_right
  exact bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iInf (h := fun _ =>
    bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_inf
      (bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_mem_right) bSet.B_ext_const)
      (h₂ := bSet.B_ext_const)))))

theorem exists_collapse_fallback_injection_of_real_code {Γ : 𝔹_collapse} {X Y : bSet 𝔹_collapse}
    (hCode : Γ ≤ bSet.injects_into X binaryReals)
    (hUncountable : Γ ≤ (bSet.injects_into Y bSet.omega)ᶜ) :
    ∃ f : bSet 𝔹_collapse, Γ ≤ bSet.is_injective_function X Y f := by
  have hXY := bSet.injects_into_trans (collapse_real_coded_injects_omegaOne hCode)
    (omegaOne_injects_into_uncountable hUncountable)
  exact bSet.exists_convert (bSet.injection_into_of_injects_into hXY) (bSet_injectiveFunction_graph_ext X Y)

#print axioms exists_collapse_fallback_injection_of_real_code
end A4CH
