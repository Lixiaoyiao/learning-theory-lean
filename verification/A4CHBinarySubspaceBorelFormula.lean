import A4CHNamedBinarySubspaceBorel

/-! First-order description of the actual Borel sigma algebra on a
named subspace of binary reals. -/

open Fol A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

def binaryCoordinateSliceValue (X n C : bSet B) : B :=
  ⨅ x : bSet B, biimp (x ∈ᴮ C) ((x ∈ᴮ X) ⊓ (n ∈ᴮ x))

/-- Free variables in order: the index, slice, and carrier. -/
def binaryCoordinateSliceFormula : bounded_formula L_ZFC 3 :=
  bd_all (bd_biimp (mem' (v 0) (v 2)) (bd_and (mem' (v 0) (v 3)) (mem' (v 1) (v 0))))

theorem realize_binaryCoordinateSliceFormula (X n C : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons n (DVec.cons C (DVec.cons X DVec.nil)))
      binaryCoordinateSliceFormula DVec.nil = binaryCoordinateSliceValue X n C := by
  simp only [binaryCoordinateSliceFormula,binaryCoordinateSliceValue,bd_biimp,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall]

private theorem binaryCoordinateSliceValue_ext_index (X C : bSet B) :
    bSet.B_ext (fun n => binaryCoordinateSliceValue X n C) := by
  intro n k
  change ((n =ᴮ k) ⊓ binaryCoordinateSliceValue X n C) ≤ binaryCoordinateSliceValue X k C
  rw [← realize_binaryCoordinateSliceFormula X n C,← realize_binaryCoordinateSliceFormula X k C]
  exact B_ext_left_realize_bounded_formula binaryCoordinateSliceFormula (DVec.cons C (DVec.cons X DVec.nil)) n k

private theorem membershipBiimp_eq (U V : bSet B) :
    (⨅ x : bSet B, biimp (x ∈ᴮ U) (x ∈ᴮ V)) = (U =ᴮ V) := by
  apply le_antisymm
  · apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf (fun x => (iInf_le _ x).trans inf_le_left)
    · rw [bSet.subset_unfold']
      exact le_iInf (fun x => (iInf_le _ x).trans inf_le_right)
  · apply le_iInf
    intro x
    exact le_inf (deduction.mp (bSet.B_ext_mem_right U V))
      (deduction.mp ((le_inf (bSet.bv_symm inf_le_left) inf_le_right).trans (bSet.B_ext_mem_right V U)))

theorem binaryCoordinateSliceValue_of_nat (X C : bSet B) (n : ℕ) :
    binaryCoordinateSliceValue X (bSet.of_nat n) C = (C =ᴮ namedBinarySubspaceCoordinate X n) := by
  unfold binaryCoordinateSliceValue
  simp only [← namedBinarySubspaceCoordinate_mem]
  exact membershipBiimp_eq _ _

def binarySubspaceGeneratorValue (X C : bSet B) : B :=
  ⨆ n : bSet B, (n ∈ᴮ bSet.omega) ⊓ binaryCoordinateSliceValue X n C

/-- Free variables in order: candidate coordinate set and carrier. -/
def binarySubspaceGeneratorFormula : bounded_formula L_ZFC 2 :=
  bd_ex (bd_and (mem' (v 0) ω')
    (PaperFormula.instantiate binaryCoordinateSliceFormula (DVec.cons (v 0) (DVec.cons (v 1) (DVec.cons (v 2) DVec.nil)))))

theorem realize_binarySubspaceGeneratorFormula (X C : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons C (DVec.cons X DVec.nil))
      binarySubspaceGeneratorFormula DVec.nil = binarySubspaceGeneratorValue X C := by
  simp only [binarySubspaceGeneratorFormula,binarySubspaceGeneratorValue,PaperFormula.realize_instantiate,DVec.map,
    realize_binaryCoordinateSliceFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_omega',boolean_realize_bounded_term,
    DVec.nth,V_exists]

private theorem binarySubspaceGenerator_lookup_checked (X C : bSet B) (n : ℕ) :
    (bSet.pair (bSet.of_nat n) C ∈ᴮ namedBinarySubspaceGeneratorGraph X) =
      (C =ᴮ namedBinarySubspaceCoordinate X n) := by
  have hFun := namedNaturalSequence_functional (namedBinarySubspaceCoordinate X)
  have hAt := namedNaturalSequence_pair (namedBinarySubspaceCoordinate X) n
  exact le_antisymm (bSet.eq_of_is_func_of_eq (le_top.trans hFun) bSet.bv_refl le_rfl (le_top.trans hAt))
    (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm le_rfl)) bSet.bv_refl (le_top.trans hAt))

set_option maxHeartbeats 1250000 in
/-- The first-order generator predicate selects exactly the members of
the existing named coordinate family, also at mixed Boolean names. -/
theorem binarySubspaceGeneratorValue_eq (X C : bSet B) :
    binarySubspaceGeneratorValue X C = (C ∈ᴮ namedBinarySubspaceGenerators X) := by
  unfold binarySubspaceGeneratorValue
  rw [omega_indexed_exists _ (binaryCoordinateSliceValue_ext_index X C)]
  simp only [binaryCoordinateSliceValue_of_nat]
  apply le_antisymm
  · apply iSup_le
    intro n
    let D := (C =ᴮ namedBinarySubspaceCoordinate X n)
    have hPow : D ≤ C ∈ᴮ bSet.bv_powerset X :=
      bSet.mem_congr (bSet.bv_symm le_rfl) bSet.bv_refl
        (le_top.trans (bSet.bv_powerset_spec.mp bSet.subset.mk_subset))
    exact bSet.mem_image_iff.mpr ⟨hPow,le_iSup_of_le (bSet.of_nat n)
      (le_inf bSet.of_nat_mem_omega (binarySubspaceGenerator_lookup_checked X C n).ge)⟩
  · have h := (bSet.mem_image_iff.mp (le_rfl : (C ∈ᴮ namedBinarySubspaceGenerators X) ≤ _)).2
    rw [omega_indexed_exists _ bSet.B_ext_pair_mem_left] at h
    exact h.trans (iSup_le fun n => le_iSup_of_le n (binarySubspaceGenerator_lookup_checked X C n).le)

def binarySubspaceGeneratorFamilyValue (X G : bSet B) : B :=
  ⨅ C : bSet B, biimp (C ∈ᴮ G) (binarySubspaceGeneratorValue X C)

/-- Free variables in order: the generator family and its carrier. -/
def binarySubspaceGeneratorFamilyFormula : bounded_formula L_ZFC 2 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate binarySubspaceGeneratorFormula (DVec.cons (v 0) (DVec.cons (v 2) DVec.nil))))

theorem realize_binarySubspaceGeneratorFamilyFormula (X G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G (DVec.cons X DVec.nil))
      binarySubspaceGeneratorFamilyFormula DVec.nil = binarySubspaceGeneratorFamilyValue X G := by
  simp only [binarySubspaceGeneratorFamilyFormula,binarySubspaceGeneratorFamilyValue,PaperFormula.realize_instantiate,
    DVec.map,realize_binarySubspaceGeneratorFormula,bd_biimp,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall]

theorem binarySubspaceGeneratorFamilyValue_eq (X G : bSet B) :
    binarySubspaceGeneratorFamilyValue X G = (G =ᴮ namedBinarySubspaceGenerators X) := by
  simp only [binarySubspaceGeneratorFamilyValue,binarySubspaceGeneratorValue_eq,membershipBiimp_eq]

def generatedBorelFamilyValue (X G σ : bSet B) : B :=
  ⨅ A : bSet B, biimp (A ∈ᴮ σ) (generatedBorelValue X G A)

/-- Free variables in order: the Borel family, carrier and generators. -/
def generatedBorelFamilyFormula : bounded_formula L_ZFC 3 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate generatedBorelFormula (DVec.cons (v 0) (DVec.cons (v 3) (DVec.cons (v 2) DVec.nil)))))

theorem realize_generatedBorelFamilyFormula (X G σ : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons σ (DVec.cons X (DVec.cons G DVec.nil))) generatedBorelFamilyFormula DVec.nil =
      generatedBorelFamilyValue X G σ := by
  simp only [generatedBorelFamilyFormula,generatedBorelFamilyValue,PaperFormula.realize_instantiate,
    DVec.map,realize_generatedBorelFormula,bd_biimp,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall]

theorem generatedBorelFamilyValue_eq (X G σ : bSet B) :
    generatedBorelFamilyValue X G σ = (σ =ᴮ generatedBorelName X G) := by
  simp only [generatedBorelFamilyValue,← generatedBorelName_mem,membershipBiimp_eq]

private theorem generatedBorelName_congr_generators {Γ : B} {X F G : bSet B}
    (h : Γ ≤ F =ᴮ G) (hG : Γ ≤ G ⊆ᴮ bSet.bv_powerset X) :
    Γ ≤ generatedBorelName X F =ᴮ generatedBorelName X G := by
  have hf := h.trans (bSet.subset_subset_of_eq F G)
  have hF : Γ ≤ F ⊆ᴮ bSet.bv_powerset X := bSet.subset_trans' (hf.trans inf_le_left) hG
  exact bSet.subset_ext
    (generatedBorelName_minimal (bSet.subset_trans' (hf.trans inf_le_left) (generatedBorelName_contains hG))
      (le_top.trans (generatedBorelName_sigmaFamily X G)))
    (generatedBorelName_minimal (bSet.subset_trans' (hf.trans inf_le_right) (generatedBorelName_contains hF))
      (le_top.trans (generatedBorelName_sigmaFamily X F)))

def binarySubspaceBorelValue (X σ : bSet B) : B :=
  ⨆ G : bSet B, binarySubspaceGeneratorFamilyValue X G ⊓ generatedBorelFamilyValue X G σ

/-- Free variables in order: the Borel family and carrier. -/
def binarySubspaceBorelFormula : bounded_formula L_ZFC 2 :=
  bd_ex (bd_and
    (PaperFormula.instantiate binarySubspaceGeneratorFamilyFormula (DVec.cons (v 0) (DVec.cons (v 2) DVec.nil)))
    (PaperFormula.instantiate generatedBorelFamilyFormula (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 0) DVec.nil)))))

/-- The first-order formula recognizes precisely the actual named
Borel family on the binary-real subspace. -/
theorem realize_binarySubspaceBorelFormula (X σ : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons σ (DVec.cons X DVec.nil))
      binarySubspaceBorelFormula DVec.nil = (σ =ᴮ namedBinarySubspaceBorel X) := by
  simp only [binarySubspaceBorelFormula,PaperFormula.realize_instantiate,DVec.map,
    realize_binarySubspaceGeneratorFamilyFormula,realize_generatedBorelFamilyFormula,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_term,DVec.nth,
    V_exists,binarySubspaceGeneratorFamilyValue_eq,generatedBorelFamilyValue_eq]
  apply le_antisymm
  · apply iSup_le
    intro G
    exact bSet.bv_trans inf_le_right
      (generatedBorelName_congr_generators inf_le_left (le_top.trans bSet.image_subset))
  · apply le_iSup_of_le (namedBinarySubspaceGenerators X)
    exact le_inf bSet.bv_refl le_rfl

/-- The actual binary-subspace Borel space predicate, with the carrier
also required to be a subset of the internal binary reals. -/
def binaryBorelSpaceFormula : bounded_formula L_ZFC 2 :=
  bd_and (subset'' (v 1) (Powerset ω')) binarySubspaceBorelFormula

theorem realize_binaryBorelSpaceFormula (X σ : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons σ (DVec.cons X DVec.nil))
      binaryBorelSpaceFormula DVec.nil =
        (X ⊆ᴮ bSet.bv_powerset bSet.omega) ⊓ (σ =ᴮ namedBinarySubspaceBorel X) := by
  simp only [binaryBorelSpaceFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_term,boolean_realize_bounded_term_Powerset',boolean_realize_bounded_term_omega',
    DVec.nth,realize_binarySubspaceBorelFormula]

#print axioms realize_binarySubspaceBorelFormula
#print axioms realize_binaryBorelSpaceFormula

end A4CH
