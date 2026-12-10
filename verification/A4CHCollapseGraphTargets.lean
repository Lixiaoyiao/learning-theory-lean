import A4CHBorelCardinality
import A4CHCanonicalTargetReadings

/-! The CH model enumerates any nonempty family of named Borel
graphs. The labels may lie in an arbitrary countably generated space. -/

open A4Borel Lattice
open collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

/-- A class of graphs coded as Borel subsets of one carrier is at most
the internal continuum. The actual collapse supplies the checked
omega-one enumeration of its arbitrary internal subclass. -/
theorem collapse_checked_targets_of_Borel_graphs {G : 𝔹_collapse}
    {Z generators targets : bSet 𝔹_collapse}
    (hFn : G ≤ bSet.is_func generators)
    (hSub : G ≤ targets ⊆ᴮ generatedBorelName Z
      (bSet.image bSet.omega (bSet.bv_powerset Z) generators))
    (hNonempty : G ≤ bSet.exists_mem targets) :
    ∃ t : (omegaOne : bSet 𝔹_collapse).type → bSet 𝔹_collapse,
      (∀ i, G ≤ t i ∈ᴮ targets) ∧
      ∀ u : bSet 𝔹_collapse, G ⊓ (u ∈ᴮ targets) ≤ ⨆ i, u =ᴮ t i := by
  have hEnum := collapse_enumerates_real_coded_family
    (bSet.injects_into_trans (bSet.injects_into_of_subset hSub) (imageGeneratedBorel_injects_reals hFn)) hNonempty
  have he : bSet.B_ext (fun f => bSet.is_function omegaOne targets f ⊓ bSet.is_surj omegaOne targets f) :=
    bSet.B_ext_inf bSet.B_ext_is_function_right (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iSup (h := fun _ =>
        bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right))))
  obtain ⟨f,hf⟩ := bSet.exists_convert (bSet.exists_surjection_of_surjects_onto hEnum) he
  obtain ⟨t,ht,_,hAll⟩ := namedOmegaOne_surjection_checked_targets
    (le_inf (hf.trans (inf_le_left.trans inf_le_left)) (hf.trans inf_le_right))
  exact ⟨t,ht,hAll⟩

#print axioms collapse_checked_targets_of_Borel_graphs

end A4CH
