import A4CHNamedTargetApplication
import A4CHNamedGraphAgreementBorel
import A4CHConceptNames

/-! The actual named evaluation graph of Borel concepts has Borel
agreement events, by the countable separating tests of the label space. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1400000 in
/-- Measurability of the original concept's preimage supplies the
literal preimage event of the materialized evaluation graph. -/
theorem namedTargetApplication_preimage_measurable {G : B} {T X Y σ τ f V : bSet B}
    (hf : G ≤ f ∈ᴮ T) (hT : G ≤ T ⊆ᴮ bSet.functions X Y)
    (hm : G ≤ conceptMeasurableValue f X σ τ) (hV : G ≤ V ∈ᴮ τ) :
    G ≤ namedGraphPreimage X (namedTargetApplicationGraph T X Y) f V ∈ᴮ σ := by
  have h := (le_inf (hm.trans (iInf_le _ V)) hV).trans bv_imp_elim
  obtain ⟨A,hA⟩ := bSet.exists_convert h (bSet.B_ext_inf bSet.B_ext_mem_left
    (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_inf
      (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right)))))
  have hFun : G ≤ bSet.is_function X Y f := bSet.mem_functions_iff.mp (bSet.mem_of_mem_subset hT hf)
  refine bSet.mem_congr ?_ bSet.bv_refl (hA.trans inf_le_left)
  apply namedEvent_eq_of_mem
  intro x
  rw [namedGraphPreimage_mem]
  have hEq := hA.trans (inf_le_right.trans (iInf_le _ x))
  have hLocal :
      G ⊓ (x ∈ᴮ A) = G ⊓ ((x ∈ᴮ X) ⊓ (⨆ y : bSet B, (y ∈ᴮ V) ⊓ (bSet.pair x y ∈ᴮ f))) :=
    le_antisymm (le_inf inf_le_left (deduction.mpr (hEq.trans biimp_mp)))
      (le_inf inf_le_left (deduction.mpr (hEq.trans biimp_mpr)))
  rw [hLocal,← inf_assoc,← inf_assoc,inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro y
  rw [namedTargetApplicationGraph_lookup]
  apply le_antisymm
  · refine le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left) (le_inf ?_ (inf_le_right.trans inf_le_right)))
    refine le_inf (bSet.prod_mem (inf_le_left.trans (inf_le_left.trans hf)) (inf_le_left.trans inf_le_right)) ?_
    exact bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset
      (inf_le_left.trans (inf_le_left.trans (bSet.subset_prod_of_is_function hFun))) (inf_le_right.trans inf_le_right))
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_right)))

set_option maxHeartbeats 1500000 in
theorem namedTargetApplication_agreement_measurable {G : B} {T X Y σ τ f g : bSet B}
    (hf : G ≤ f ∈ᴮ T) (hg : G ≤ g ∈ᴮ T) (hT : G ≤ T ⊆ᴮ bSet.functions X Y)
    (hσ : G ≤ sigmaFamilyValue X σ)
    (hmf : G ≤ conceptMeasurableValue f X σ τ) (hmg : G ≤ conceptMeasurableValue g X σ τ)
    (C : ℕ → bSet B) (hC : ∀ i, G ≤ C i ∈ᴮ τ)
    (hSep : ∀ y z : bSet B, ((G ⊓ (y ∈ᴮ Y)) ⊓ (z ∈ᴮ Y)) ⊓
      (⨅ n : ℕ, biimp (y ∈ᴮ C n) (z ∈ᴮ C n)) ≤ y =ᴮ z) :
    G ≤ graphAgreementEvent X (namedTargetApplicationGraph T X Y) f g ∈ᴮ σ := by
  have hFn := namedTargetApplicationGraph_is_function T X Y hT
  refine graphAgreementEvent_measurable_of_countable_tests C hσ
    (hFn.trans (inf_le_left.trans inf_le_left))
    (fun i => namedTargetApplication_preimage_measurable hf hT hmf (hC i))
    (fun i => namedTargetApplication_preimage_measurable hg hT hmg (hC i)) ?_
  intro x
  let D := G ⊓ (x ∈ᴮ X)
  have hF : D ≤ bSet.is_function X Y f := bSet.mem_functions_iff.mp
    (inf_le_left.trans (bSet.mem_of_mem_subset hT hf))
  have hG : D ≤ bSet.is_function X Y g := bSet.mem_functions_iff.mp
    (inf_le_left.trans (bSet.mem_of_mem_subset hT hg))
  have hx : D ≤ x ∈ᴮ X := inf_le_right
  obtain ⟨y,hy,hFy⟩ := namedFunction_value_exists hF hx
  obtain ⟨z,hz,hGz⟩ := namedFunction_value_exists hG hx
  refine ⟨y,z,?_,?_,?_⟩
  · rw [namedTargetApplicationGraph_lookup]
    exact le_inf (le_inf (bSet.prod_mem (inf_le_left.trans hf) hx) hy) hFy
  · rw [namedTargetApplicationGraph_lookup]
    exact le_inf (le_inf (bSet.prod_mem (inf_le_left.trans hg) hx) hz) hGz
  · exact (le_inf (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans hy))
      (inf_le_left.trans hz)) inf_le_right).trans (hSep y z)

#print axioms namedTargetApplication_agreement_measurable

end A4CH
