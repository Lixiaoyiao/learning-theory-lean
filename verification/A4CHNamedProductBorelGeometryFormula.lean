import A4CHBinarySubspaceBorelFormula
import A4CHNamedIidStageFormula
import A4CHNamedProductSections

/-! First-order names for the actual measurable rectangles of a pair of
named spaces and the sigma algebra that they generate. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

def namedRectangleGeneratorValue (Z σ τ R : bSet B) : B :=
  (R ∈ᴮ bSet.bv_powerset Z) ⊓ ⨆ U : bSet B, ⨆ W : bSet B,
    ((U ∈ᴮ σ) ⊓ (W ∈ᴮ τ)) ⊓ (R =ᴮ bSet.prod U W)

/-- A candidate generator is a measurable rectangle. The arguments
are the candidate, the product carrier and the two measurable families. -/
def namedRectangleGeneratorFormula : F 4 :=
  bd_and (mem' (v 0) (Powerset (v 1))) (bd_ex (bd_ex
    (bd_and (bd_and (mem' (v 1) (v 4)) (mem' (v 0) (v 5)))
      (PaperFormula.instantiate productSpaceFormula (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil)))))))

theorem namedRectangleGeneratorFormula_realize (Z σ τ R : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons R (.cons Z (.cons σ (.cons τ .nil))))
      namedRectangleGeneratorFormula .nil = namedRectangleGeneratorValue Z σ τ R := by
  simp only [namedRectangleGeneratorFormula,namedRectangleGeneratorValue,
    PaperFormula.realize_instantiate,DVec.map,productSpaceFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_Powerset',boolean_realize_bounded_term,DVec.nth,V_exists]

def namedRectangleGeneratorFamilyValue (Z σ τ R : bSet B) : B :=
  ⨅ W : bSet B, biimp (W ∈ᴮ R) (namedRectangleGeneratorValue Z σ τ W)

/-- The given family contains exactly the measurable rectangles. The
arguments are the family, the product carrier and the marginal sigma algebras. -/
def namedRectangleGeneratorFamilyFormula : F 4 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate namedRectangleGeneratorFormula (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) .nil))))))

theorem namedRectangleGeneratorFamilyFormula_realize (Z σ τ R : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons R (.cons Z (.cons σ (.cons τ .nil))))
      namedRectangleGeneratorFamilyFormula .nil = namedRectangleGeneratorFamilyValue Z σ τ R := by
  simp only [namedRectangleGeneratorFamilyFormula,namedRectangleGeneratorFamilyValue,bd_biimp,
    PaperFormula.realize_instantiate,DVec.map,namedRectangleGeneratorFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall]

private theorem productGeometry_membershipBiimp_eq (U W : bSet B) :
    (⨅ z : bSet B, biimp (z ∈ᴮ U) (z ∈ᴮ W)) = (U =ᴮ W) := by
  apply le_antisymm
  · apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf (fun z => (iInf_le _ z).trans biimp_mp)
    · rw [bSet.subset_unfold']
      exact le_iInf (fun z => (iInf_le _ z).trans biimp_mpr)
  · apply le_iInf
    intro z
    exact le_inf (_root_.deduction.mp (bSet.B_ext_mem_right U W))
      (_root_.deduction.mp ((le_inf (bSet.bv_symm inf_le_left) inf_le_right).trans (bSet.B_ext_mem_right W U)))

theorem namedRectangleGeneratorFamilyValue_eq (S X σ τ R : bSet B) :
    namedRectangleGeneratorFamilyValue (bSet.prod S X) σ τ R = (R =ᴮ namedRectangleGenerators S X σ τ) := by
  unfold namedRectangleGeneratorFamilyValue namedRectangleGeneratorValue
  simp only [← namedRectangleGenerators_mem]
  exact productGeometry_membershipBiimp_eq _ _

private theorem namedRectangleGeneratorFamily_ext (σ τ R : bSet B) :
    bSet.B_ext (fun Z => namedRectangleGeneratorFamilyValue Z σ τ R) := by
  have hP (W : bSet B) : bSet.B_ext (fun Z => W ∈ᴮ bSet.bv_powerset Z) :=
    bSet.B_ext_term _ _ bSet.B_ext_mem_right (fun h => bSet.bv_powerset_congr h)
  have hM (W : bSet B) : bSet.B_ext (fun Z => namedRectangleGeneratorValue Z σ τ W) :=
    bSet.B_ext_inf (hP W) bSet.B_ext_const
  exact bSet.B_ext_iInf (h := fun W => bSet.B_ext_inf
    (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := hM W))
    (bSet.B_ext_imp (h₁ := hM W) (h₂ := bSet.B_ext_const)))

private theorem namedGeneratedBorel_congr {D : B} {Z Z' A A' : bSet B}
    (hZ : D ≤ Z =ᴮ Z') (hA : D ≤ A =ᴮ A') :
    D ≤ generatedBorelName Z A =ᴮ generatedBorelName Z' A' := by
  let W := generatedBorelName Z A
  let p := DVec.cons W (DVec.cons Z (DVec.cons A DVec.nil))
  let q := DVec.cons W (DVec.cons Z' (DVec.cons A' DVec.nil))
  have h₀ : D ≤ boolean_realize_bounded_formula (S := V B) p generatedBorelFamilyFormula .nil := by
    change D ≤ boolean_realize_bounded_formula (S := V B) (.cons W (.cons Z (.cons A .nil)))
      generatedBorelFamilyFormula .nil
    rw [realize_generatedBorelFamilyFormula,generatedBorelFamilyValue_eq]
    exact bSet.bv_refl
  have h : D ≤ ⨅ j : Fin 3, (V B).eq (p.nth' j) (q.nth' j) := by
    apply le_iInf
    intro j
    fin_cases j
    · exact bSet.bv_refl
    · exact hZ
    · exact hA
  have h₁ := (le_inf h h₀).trans (boolean_realize_bounded_formula_congr
    (inferInstance : Nonempty (V B)) p q generatedBorelFamilyFormula .nil)
  change D ≤ boolean_realize_bounded_formula (S := V B) (.cons W (.cons Z' (.cons A' .nil)))
    generatedBorelFamilyFormula .nil at h₁
  rw [realize_generatedBorelFamilyFormula,generatedBorelFamilyValue_eq] at h₁
  exact h₁

/-- The family of product-Borel sets on the given two carriers and
marginal sigma algebras, using actual internal set and family witnesses. -/
def namedProductBorelFamilyFormula : F 5 :=
  bd_ex (bd_ex (bd_and
    (PaperFormula.instantiate productSpaceFormula (.cons (v 1) (.cons (v 3) (.cons (v 4) .nil))))
    (bd_and
      (PaperFormula.instantiate namedRectangleGeneratorFamilyFormula (.cons (v 0) (.cons (v 1)
        (.cons (v 5) (.cons (v 6) .nil)))))
      (PaperFormula.instantiate generatedBorelFamilyFormula (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil)))))))

set_option maxHeartbeats 1200000 in
theorem namedProductBorelFamilyFormula_realize (S X σ τ J : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons J (.cons S (.cons X (.cons σ (.cons τ .nil)))))
      namedProductBorelFamilyFormula .nil = (J =ᴮ namedProductBorel S X σ τ) := by
  simp only [namedProductBorelFamilyFormula,PaperFormula.realize_instantiate,DVec.map,
    productSpaceFormula_realize,namedRectangleGeneratorFamilyFormula_realize,
    realize_generatedBorelFamilyFormula,generatedBorelFamilyValue_eq,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_term,DVec.nth,V_exists]
  apply le_antisymm
  · apply iSup_le
    intro Z
    apply iSup_le
    intro R
    let D := (Z =ᴮ bSet.prod S X) ⊓ (namedRectangleGeneratorFamilyValue Z σ τ R ⊓
      (J =ᴮ generatedBorelName Z R))
    have hR : D ≤ R =ᴮ namedRectangleGenerators S X σ τ :=
      ((le_inf (inf_le_left : D ≤ Z =ᴮ bSet.prod S X) (inf_le_right.trans inf_le_left)).trans
        (namedRectangleGeneratorFamily_ext σ τ R Z (bSet.prod S X))).trans_eq
          (namedRectangleGeneratorFamilyValue_eq S X σ τ R)
    exact bSet.bv_trans (inf_le_right.trans inf_le_right) (namedGeneratedBorel_congr inf_le_left hR)
  · apply le_iSup_of_le (bSet.prod S X)
    apply le_iSup_of_le (namedRectangleGenerators S X σ τ)
    exact le_inf bSet.bv_refl (le_inf
      (bSet.bv_refl.trans_eq (namedRectangleGeneratorFamilyValue_eq S X σ τ (namedRectangleGenerators S X σ τ)).symm)
      le_rfl)

#print axioms namedRectangleGeneratorFamilyFormula_realize
#print axioms namedProductBorelFamilyFormula_realize
end A4CH
