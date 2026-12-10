import A4CHNamedBinarySubspaceBorel
import A4CHNamedCountableSeparatedSingletons

/-! Measurable named singletons and literal label fibres for binary-real
subspaces with the coordinate-generated Borel structure. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedBinarySubspaceSingleton_measurable {G : B} {Y y : bSet B}
    (hY : G ≤ Y ⊆ᴮ binaryReals) (hy : G ≤ y ∈ᴮ Y) :
    G ≤ ({y} : bSet B) ∈ᴮ namedBinarySubspaceBorel Y :=
  namedSingleton_measurable_of_countable_separation (namedBinarySubspaceCoordinate Y)
    (le_top.trans (generatedBorelName_sigmaFamily Y _))
    (fun n => le_top.trans (namedBinarySubspaceCoordinate_measurable Y n))
    (namedBinarySubspaceCoordinates_separate hY) hy

/-- The literal measurable-singleton port of the iid training law,
for the named coordinate-generated binary-real subspace. -/
theorem namedBinarySubspaceSingletons_measurable {G : B} {Y : bSet B}
    (hY : G ≤ Y ⊆ᴮ binaryReals) :
    G ≤ ⨅ y : bSet B, (y ∈ᴮ Y) ⟹ (({y} : bSet B) ∈ᴮ namedBinarySubspaceBorel Y) := by
  apply le_iInf
  intro y
  rw [← deduction]
  exact namedBinarySubspaceSingleton_measurable (inf_le_left.trans hY) inf_le_right

theorem namedBinarySubspaceLabelFiber_measurable {G : B} {X σ Y f y : bSet B}
    (hY : G ≤ Y ⊆ᴮ binaryReals) (hy : G ≤ y ∈ᴮ Y)
    (hf : G ≤ conceptMeasurableValue f X σ (namedBinarySubspaceBorel Y)) :
    G ≤ namedLabelFiber X f y ∈ᴮ σ :=
  namedLabelFiber_measurable_of_concept hf (namedBinarySubspaceSingleton_measurable hY hy)

#print axioms namedBinarySubspaceSingletons_measurable
#print axioms namedBinarySubspaceLabelFiber_measurable
end A4CH
