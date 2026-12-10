import A4CHNamedTrainingRecordBijection
import A4NamedFunctionPreimageBorel

/-! The existing transport of training events is the inverse image
under the actual recoding function. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedTrainingRecordMap_preimage (n : ℕ) (X U : bSet B) :
    (⊤ : B) ≤ namedPreimage (namedTrainingRecordMap n X) (namedIidCarrier n X) U =ᴮ
      namedTrainingArrayPullback n X U := by
  let Z := namedIidCarrier n X
  let f := namedTrainingRecordMap n X
  let P := namedPreimage f Z U
  let Q := namedTrainingArrayPullback n X U
  apply namedEvent_eq_of_mem
  intro z
  rw [top_inf_eq,top_inf_eq]
  change (z ∈ᴮ P) = (z ∈ᴮ Q)
  let D := z ∈ᴮ Z
  obtain ⟨a,ha,he⟩ := namedIidCylinder_exists_tuple n (fun _ => X) z (show D ≤ _ from le_rfl)
  let v := atomicTupleName n a
  let s := namedTrainingArrayGraph a
  have hGraph : D ≤ bSet.pair z s ∈ᴮ f :=
    bSet.mem_congr (bSet.pair_congr (bSet.bv_symm he) bSet.bv_refl) bSet.bv_refl
      (namedTrainingRecordMap_evaluates n X a ha)
  have h1 : D ⊓ (z ∈ᴮ P) = D ⊓ (s ∈ᴮ U) :=
    namedPreimage_value_on
      ((le_top.trans (namedTrainingRecordMap_is_function n X)).trans (inf_le_left.trans inf_le_left))
      le_rfl hGraph
  have h2 : D ⊓ (z ∈ᴮ Q) = D ⊓ (v ∈ᴮ Q) :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans he) bSet.bv_refl inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he)) bSet.bv_refl inf_le_right))
  have hv : D ≤ v ∈ᴮ Z := bSet.mem_congr he bSet.bv_refl le_rfl
  have h3 : D ⊓ (v ∈ᴮ Q) = D ⊓ (s ∈ᴮ U) := by
    rw [namedTrainingArrayPullback_mem_tuple, ← inf_assoc, inf_eq_left.mpr hv]
  have hP : (z ∈ᴮ P) ≤ D := (namedPreimage_mem f Z U z).le.trans inf_le_left
  have hQ : (z ∈ᴮ Q) ≤ D := (namedTrainingArrayPullback_mem n X U z).le.trans inf_le_left
  exact (inf_eq_right.mpr hP).symm.trans (h1.trans (h3.symm.trans (h2.symm.trans (inf_eq_right.mpr hQ))))

#print axioms namedTrainingRecordMap_preimage

end A4CH