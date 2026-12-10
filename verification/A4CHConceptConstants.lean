import A4CHBorelCardinality

/-! Constant graphs inhabit the full named measurable concept family. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def namedConstantGraph (X y : bSet B) : bSet B :=
  bSet.functionMk (u := X) (fun _ => y) (fun _ _ => bSet.bv_refl)

private theorem namedConstantGraph_pair (X y x z : bSet B) :
    (bSet.pair x z ∈ᴮ namedConstantGraph X y) = (x ∈ᴮ X) ⊓ (z =ᴮ y) := by
  unfold namedConstantGraph
  simp only [bSet.mem_unfold,bSet.functionMk_type,bSet.functionMk_bval,bSet.functionMk_func]
  rw [iSup_inf_eq']
  apply iSup_congr
  intro i
  apply le_antisymm
  · obtain ⟨hx,hz⟩ := bSet.pair_eq_pair_iff.mp
      (show (X.bval i ⊓ (bSet.pair x z =ᴮ bSet.pair (X.func i) y)) ≤ _ from inf_le_right)
    exact le_inf (le_inf inf_le_left hx) hz
  · exact le_inf (inf_le_left.trans inf_le_left)
      (bSet.pair_congr (inf_le_left.trans inf_le_right) inf_le_right)

private theorem namedConstantGraph_function {Γ : B} (X Y y : bSet B) (hy : Γ ≤ y ∈ᴮ Y) :
    Γ ≤ bSet.is_function X Y (namedConstantGraph X y) := by
  refine le_inf (le_inf (le_top.trans (bSet.functionMk_is_func _ _)) ?_) ?_
  · apply le_iInf
    intro x
    rw [← deduction]
    exact le_iSup_of_le y (le_inf (inf_le_left.trans hy) (by rw [namedConstantGraph_pair]; exact le_inf inf_le_right bSet.bv_refl))
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro p
    rw [← deduction]
    simp only [namedConstantGraph,bSet.mem_unfold (u := p),bSet.functionMk_type,bSet.functionMk_bval,bSet.functionMk_func]
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans inf_le_right)) bSet.bv_refl
      (bSet.prod_mem ((inf_le_right.trans inf_le_left).trans (bSet.mem_mk' X i)) (inf_le_left.trans hy))

private theorem constant_preimage_mem (X y U x : bSet B) :
    (⨆ z : bSet B, (z ∈ᴮ U) ⊓ (bSet.pair x z ∈ᴮ namedConstantGraph X y)) =
      (x ∈ᴮ X) ⊓ (y ∈ᴮ U) := by
  simp only [namedConstantGraph_pair]
  apply le_antisymm
  · apply iSup_le
    intro z
    exact le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr (inf_le_right.trans inf_le_right) bSet.bv_refl inf_le_left)
  · exact le_iSup_of_le y (le_inf inf_le_right (le_inf inf_le_left bSet.bv_refl))

private theorem generatedBorel_universe (X G : bSet B) :
    (⊤ : B) ≤ X ∈ᴮ generatedBorelName X G := by
  have hs := generatedBorelName_sigmaFamily X G
  have hEmpty := hs.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hCompl : (⊤ : B) ≤ relativeComplementValue X ∅ X := by
    refine le_inf bSet.subset_self (le_iInf fun x => ?_)
    rw [← deduction,top_inf_eq]
    have he : (x ∈ᴮ (∅ : bSet B)) = ⊥ := le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
    rw [he,compl_bot]
    exact le_inf (imp_top _) (deduction.mp inf_le_left)
  have hc := ((hs.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ ∅)).trans (iInf_le _ X)
  exact (le_inf hc (le_inf hEmpty hCompl)).trans bv_imp_elim

private theorem namedConstantGraph_measurable (X y GX Y GY : bSet B) :
    (⊤ : B) ≤ conceptMeasurableValue (namedConstantGraph X y) X
      (generatedBorelName X GX) (generatedBorelName Y GY) := by
  apply le_iInf
  intro U
  rw [← deduction,top_inf_eq]
  let Δ := U ∈ᴮ generatedBorelName Y GY
  let q := y ∈ᴮ U
  have hSplit : Δ = (Δ ⊓ q) ⊔ (Δ ⊓ qᶜ) := by
    rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  change Δ ≤ _
  rw [hSplit]
  apply sup_le
  · refine le_iSup_of_le X (le_inf (le_top.trans (generatedBorel_universe X GX)) ?_)
    unfold conceptPreimageValue
    apply le_iInf
    intro x
    rw [constant_preimage_mem,← inf_assoc,inf_idem]
    apply le_inf
    · rw [← deduction]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    · exact deduction.mp (inf_le_right.trans inf_le_left)
  · have hEmpty := (generatedBorelName_sigmaFamily X GX).trans
      (inf_le_left.trans (inf_le_left.trans inf_le_right))
    refine le_iSup_of_le (∅ : bSet B) (le_inf (le_top.trans hEmpty) ?_)
    unfold conceptPreimageValue
    apply le_iInf
    intro x
    rw [constant_preimage_mem,← inf_assoc,inf_idem]
    have he : (x ∈ᴮ (∅ : bSet B)) = ⊥ := le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
    rw [he]
    exact le_inf (deduction.mp (inf_le_right.trans bot_le)) (deduction.mp
      (((le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot)))

theorem namedBorelConcepts_nonempty {Γ : B} (X Y GX GY y : bSet B) (hy : Γ ≤ y ∈ᴮ Y) :
    Γ ≤ bSet.exists_mem (namedBorelConcepts X Y GX GY) := by
  apply le_iSup_of_le (namedConstantGraph X y)
  rw [namedBorelConcepts_mem_function]
  exact le_inf (namedConstantGraph_function X Y y hy) (le_top.trans (namedConstantGraph_measurable X y GX Y GY))

open collapse_algebra in
/-- For binary labels the class is automatically inhabited by the empty
binary sequence, so the complete internal class admits an ω₁-enumeration. -/
theorem collapse_enumerates_countablyGeneratedBinaryConcepts {Γ : 𝔹_collapse} {X generators : bSet 𝔹_collapse}
    (hFunc : Γ ≤ bSet.is_func generators) :
    Γ ≤ bSet.surjects_onto omegaOne (namedBorelConcepts X binaryReals
      (bSet.image bSet.omega (bSet.bv_powerset X) generators) namedCoordinateGenerators) :=
  collapse_enumerates_countablyGeneratedBorelConcepts hFunc
    (namedBorelConcepts_nonempty _ _ _ _ ∅ (bSet.bv_powerset_spec.mp bSet.empty_subset))

#print axioms namedBorelConcepts_nonempty
#print axioms collapse_enumerates_countablyGeneratedBinaryConcepts

end A4CH
