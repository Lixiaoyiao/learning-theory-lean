import A4CHBinaryInterleaving

/-! Inject the internal function-space codomain pointwise, then interleave
binary real codes to enumerate the named concept family under CH. -/

open Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def namedComposition (X Y Z f g : bSet B) : bSet B :=
  bSet.subset.mk (u := bSet.prod X Z) (fun p =>
    ⨆ b : bSet B, (b ∈ᴮ Y) ⊓ (bSet.pair (X.func p.1) b ∈ᴮ f) ⊓
      (bSet.pair b (Z.func p.2) ∈ᴮ g))

private theorem subsetName_mono {Γ : B} (U : bSet B) {s t : U.type → B}
    (h : ∀ i, Γ ⊓ s i ≤ t i) : Γ ≤ bSet.subset.mk (u := U) s ⊆ᴮ bSet.subset.mk (u := U) t := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro z
  rw [← deduction]
  have hz : Γ ⊓ (z ∈ᴮ bSet.subset.mk (u := U) s) ≤
      ⨆ i : U.type, (z =ᴮ U.func i) ⊓ (s i ⊓ U.bval i) :=
    inf_le_right.trans (bSet.mem_subset.mk_iff.mp le_rfl)
  refine (le_inf le_rfl hz).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  apply bSet.mem_subset.mk_iff.mpr
  apply le_iSup_of_le i
  exact le_inf (inf_le_right.trans inf_le_left)
    (le_inf ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans (h i))
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))

private theorem namedComposition_congr_left {Γ : B} (X Y Z g : bSet B) {f f' : bSet B}
    (h : Γ ≤ f =ᴮ f') : Γ ≤ namedComposition X Y Z f g =ᴮ namedComposition X Y Z f' g := by
  have step {f f' : bSet B} (h : Γ ≤ f =ᴮ f') : Γ ≤ namedComposition X Y Z f g ⊆ᴮ namedComposition X Y Z f' g := by
    apply subsetName_mono
    intro i
    rw [inf_iSup_eq']
    apply iSup_le
    intro b
    apply le_iSup_of_le b
    exact le_inf (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) (inf_le_right.trans (inf_le_left.trans inf_le_right))))
      (inf_le_right.trans inf_le_right)
  exact bSet.subset_ext (step h) (step (bSet.bv_symm h))

private theorem namedComposition_is_function {Γ : B} {X Y Z f g : bSet B}
    (hf : Γ ≤ bSet.is_function X Y f) (hg : Γ ≤ bSet.is_function Y Z g) :
    Γ ≤ bSet.is_function X Z (namedComposition X Y Z f g) := by
  let h := bSet.is_func'_of_is_function hf
  let k := bSet.is_func'_of_is_function hg
  exact le_inf (le_inf (bSet.is_func'_comp_is_func h k) (bSet.is_func'_comp_is_total h k)) bSet.subset.mk_subset

private theorem composition_cancelRight_subset {Γ : B} {X Y Z f h g : bSet B}
    (hf : Γ ≤ bSet.is_function X Y f) (hh : Γ ≤ bSet.is_function X Y h)
    (hg : Γ ≤ bSet.is_function Y Z g) (hi : Γ ≤ bSet.is_inj g)
    (he : Γ ≤ namedComposition X Y Z f g =ᴮ namedComposition X Y Z h g) : Γ ≤ f ⊆ᴮ h := by
  rw [bSet.subset_unfold']
  apply le_iInf
  intro p
  rw [← deduction]
  let Δ := Γ ⊓ (p ∈ᴮ f)
  have hΓ : Δ ≤ Γ := inf_le_left
  obtain ⟨x,hx,y,hy,hp⟩ := bSet.mem_prod_iff₂.mp
    (bSet.mem_of_mem_subset (hΓ.trans (bSet.subset_prod_of_is_function hf)) (show Δ ≤ p ∈ᴮ f from inf_le_right))
  have hPair : Δ ≤ bSet.pair x y ∈ᴮ f := bSet.mem_congr hp bSet.bv_refl inf_le_right
  let z := bSet.function_eval (hΓ.trans hg) y hy
  have hz : Δ ≤ (z ∈ᴮ Z) ⊓ (bSet.pair y z ∈ᴮ g) := bSet.function_eval_spec
  have hfg : Δ ≤ bSet.pair x z ∈ᴮ namedComposition X Y Z f g :=
    (bSet.mem_is_func'_comp_iff (bSet.is_func'_of_is_function hf) (bSet.is_func'_of_is_function hg)).mpr
      ⟨hx,hz.trans inf_le_left,le_iSup_of_le y (le_inf hy (le_inf hPair (hz.trans inf_le_right)))⟩
  have hhg : Δ ≤ bSet.pair x z ∈ᴮ namedComposition X Y Z h g :=
    bSet.mem_congr bSet.bv_refl (hΓ.trans he) hfg
  have hEx := ((bSet.mem_is_func'_comp_iff (bSet.is_func'_of_is_function hh)
    (bSet.is_func'_of_is_function hg)).mp hhg).2.2
  obtain ⟨y',hWitness⟩ := bSet.exists_convert hEx
    (bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_inf bSet.B_ext_pair_mem_right bSet.B_ext_pair_mem_left))
  have heY : Δ ≤ y =ᴮ y' := bSet.eq_of_is_inj_of_eq (hΓ.trans hi) bSet.bv_refl
    (hz.trans inf_le_right) (hWitness.trans (inf_le_right.trans inf_le_right))
  have hp' : Δ ≤ p =ᴮ bSet.pair x y' := bSet.bv_trans hp (bSet.pair_congr bSet.bv_refl heY)
  exact bSet.mem_congr (bSet.bv_symm hp') bSet.bv_refl (hWitness.trans (inf_le_right.trans inf_le_left))

private theorem composition_cancelRight {Γ : B} {X Y Z f h g : bSet B}
    (hf : Γ ≤ bSet.is_function X Y f) (hh : Γ ≤ bSet.is_function X Y h)
    (hg : Γ ≤ bSet.is_function Y Z g) (hi : Γ ≤ bSet.is_inj g)
    (he : Γ ≤ namedComposition X Y Z f g =ᴮ namedComposition X Y Z h g) : Γ ≤ f =ᴮ h :=
  bSet.subset_ext (composition_cancelRight_subset hf hh hg hi he)
    (composition_cancelRight_subset hh hf hg hi (bSet.bv_symm he))

/-- Pointwise application of a named injection gives an internal
injection of the corresponding function spaces. -/
theorem functions_inject_of_codomain_injects {Γ : B} {X Y Z : bSet B} (h : Γ ≤ bSet.injects_into Y Z) :
    Γ ≤ bSet.injects_into (bSet.functions X Y) (bSet.functions X Z) := by
  refine (bSet.injects_into_iff_injection_into.mp h).trans ?_
  apply iSup_le
  intro g
  let Δ := bSet.is_injective_function Y Z g
  have hg : Δ ≤ bSet.is_function Y Z g := inf_le_left
  have hi : Δ ≤ bSet.is_inj g := inf_le_right
  apply injectionFromNamedValues (fun f => namedComposition X Y Z f g)
    (fun _ _ => namedComposition_congr_left X Y Z g le_rfl)
  · intro f
    exact bSet.mem_functions_iff.mpr
      (namedComposition_is_function (bSet.mem_functions_iff.mp inf_le_right) (inf_le_left.trans hg))
  · intro Ξ f f' hΞ hf hf' he
    exact composition_cancelRight (bSet.mem_functions_iff.mp hf) (bSet.mem_functions_iff.mp hf')
      (hΞ.trans hg) (hΞ.trans hi) he

/-- Provided the input Borel algebra is coded by binary reals, the full
internal binary-labelled concept class has a binary-real code. -/
theorem namedBorelConcepts_injects_reals {Γ : B} {X GX : bSet B}
    (h : Γ ≤ bSet.injects_into (A4Borel.generatedBorelName X GX) binaryReals) :
    Γ ≤ bSet.injects_into (namedBorelConcepts X binaryReals GX namedCoordinateGenerators) binaryReals :=
  bSet.injects_into_trans (le_top.trans (namedBorelConcepts_injects_preimageSequences X GX))
    (bSet.injects_into_trans (functions_inject_of_codomain_injects h) (le_top.trans binaryRealSequences_injects_reals))

open collapse_algebra in
/-- The actual collapse model enumerates the full nonempty binary-labelled
Borel concept class once its input Borel algebra has an internal real code. -/
theorem collapse_enumerates_namedBorelConcepts {Γ : 𝔹_collapse} {X GX : bSet 𝔹_collapse}
    (hCode : Γ ≤ bSet.injects_into (A4Borel.generatedBorelName X GX) binaryReals)
    (hNonempty : Γ ≤ bSet.exists_mem (namedBorelConcepts X binaryReals GX namedCoordinateGenerators)) :
    Γ ≤ bSet.surjects_onto omegaOne (namedBorelConcepts X binaryReals GX namedCoordinateGenerators) :=
  collapse_enumerates_real_coded_family (namedBorelConcepts_injects_reals hCode) hNonempty

/-- For a named source contained in the natural numbers, its Borel
sets already form a subfamily of the binary reals. -/
theorem namedInputBorel_injects_reals_of_nat_subset {Γ : B} {X GX : bSet B}
    (hX : Γ ≤ X ⊆ᴮ bSet.omega) : Γ ≤ bSet.injects_into (A4Borel.generatedBorelName X GX) binaryReals := by
  apply bSet.injects_into_of_subset
  rw [bSet.subset_unfold']
  apply le_iInf
  intro A
  rw [← deduction]
  let S := A4Borel.generatedBorelName X GX
  have hS : (⊤ : B) ≤ S ⊆ᴮ bSet.bv_powerset X := bSet.subset.mk_subset
  have hA : Γ ⊓ (A ∈ᴮ S) ≤ A ⊆ᴮ X :=
    bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset (le_top.trans hS) inf_le_right)
  exact bSet.bv_powerset_spec.mp (bSet.subset_trans' hA (inf_le_left.trans hX))

open collapse_algebra in
theorem collapse_enumerates_namedBorelConcepts_of_nat_subset {Γ : 𝔹_collapse} {X GX : bSet 𝔹_collapse}
    (hX : Γ ≤ X ⊆ᴮ bSet.omega)
    (hNonempty : Γ ≤ bSet.exists_mem (namedBorelConcepts X binaryReals GX namedCoordinateGenerators)) :
    Γ ≤ bSet.surjects_onto omegaOne (namedBorelConcepts X binaryReals GX namedCoordinateGenerators) :=
  collapse_enumerates_namedBorelConcepts (namedInputBorel_injects_reals_of_nat_subset hX) hNonempty

#print axioms functions_inject_of_codomain_injects
#print axioms namedBorelConcepts_injects_reals
#print axioms collapse_enumerates_namedBorelConcepts
#print axioms collapse_enumerates_namedBorelConcepts_of_nat_subset

end A4CH
