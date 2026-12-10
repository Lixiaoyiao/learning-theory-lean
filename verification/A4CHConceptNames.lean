import A4GeneratedBorel

/-! Measurable hypotheses form an actual named subfamily of internal
function graphs, using the model's generated Borel algebras. -/

open Fol Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- The set `A` is the preimage of `U` under the actual named function
graph, with the source carrier enforced pointwise. -/
def conceptPreimageValue (f X U A : bSet B) : B :=
  ⨅ x : bSet B, biimp (x ∈ᴮ A) ((x ∈ᴮ X) ⊓
    ⨆ y : bSet B, (y ∈ᴮ U) ⊓ (bSet.pair x y ∈ᴮ f))

def conceptPreimageFormula : bounded_formula L_ZFC 4 :=
  bd_all (bd_biimp (mem' (v 0) (v 4)) (bd_and (mem' (v 0) (v 2))
    (bd_ex (bd_and (mem' (v 0) (v 4)) (mem' (pair' (v 1) (v 0)) (v 2))))))

theorem conceptPreimageFormula_realize (f X U A : V B) :
    boolean_realize_bounded_formula (DVec.cons f (DVec.cons X (DVec.cons U (DVec.cons A DVec.nil))))
      conceptPreimageFormula DVec.nil = conceptPreimageValue f X U A := by
  simp only [conceptPreimageFormula,conceptPreimageValue,bd_biimp,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall,V_exists]

/-- Test measurability using every internal Borel label set, so the
quantifier includes new sets in the Boolean model. -/
def conceptMeasurableValue (f X source target : bSet B) : B :=
  ⨅ U : bSet B, (U ∈ᴮ target) ⟹ ⨆ A : bSet B, (A ∈ᴮ source) ⊓ conceptPreimageValue f X U A

def conceptMeasurableFormula : bounded_formula L_ZFC 4 :=
  bd_all (bd_imp (mem' (v 0) (v 4))
    (bd_ex (bd_and (mem' (v 0) (v 4))
      (PaperFormula.instantiate conceptPreimageFormula
        (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 1) (DVec.cons (v 0) DVec.nil))))))))

theorem conceptMeasurableFormula_realize (f X source target : V B) :
    boolean_realize_bounded_formula (DVec.cons f (DVec.cons X (DVec.cons source (DVec.cons target DVec.nil))))
      conceptMeasurableFormula DVec.nil = conceptMeasurableValue f X source target := by
  simp only [conceptMeasurableFormula,conceptMeasurableValue,PaperFormula.realize_instantiate,
    DVec.map,conceptPreimageFormula_realize,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,boolean_realize_bounded_formula,
    DVec.nth,V_forall,V_exists]

theorem conceptMeasurable_ext (X source target : bSet B) :
    bSet.B_ext (fun f => conceptMeasurableValue f X source target) := by
  intro f g
  change (f =ᴮ g) ⊓ conceptMeasurableValue f X source target ≤ conceptMeasurableValue g X source target
  rw [← conceptMeasurableFormula_realize f X source target,← conceptMeasurableFormula_realize g X source target]
  exact B_ext_left_realize_bounded_formula conceptMeasurableFormula
    (DVec.cons X (DVec.cons source (DVec.cons target DVec.nil))) f g

/-- The internal carrier of all measurable concepts between two
generated Borel spaces. -/
def namedBorelConcepts (X Y GX GY : bSet B) : bSet B :=
  let source := generatedBorelName X GX
  let target := generatedBorelName Y GY
  let allFunctions := bSet.functions X Y
  bSet.subset.mk (u := allFunctions) (fun i => conceptMeasurableValue (allFunctions.func i) X source target)

theorem namedBorelConcepts_mem (X Y GX GY f : bSet B) :
    (f ∈ᴮ namedBorelConcepts X Y GX GY) = (f ∈ᴮ bSet.functions X Y) ⊓
      conceptMeasurableValue f X (generatedBorelName X GX) (generatedBorelName Y GY) := by
  let source := generatedBorelName X GX
  let target := generatedBorelName Y GY
  exact comprehension_mem_value (bSet.functions X Y) (fun f => conceptMeasurableValue f X source target)
    (conceptMeasurable_ext X source target) f

theorem namedBorelConcepts_mem_function (X Y GX GY f : bSet B) :
    (f ∈ᴮ namedBorelConcepts X Y GX GY) = bSet.is_function X Y f ⊓
      conceptMeasurableValue f X (generatedBorelName X GX) (generatedBorelName Y GY) := by
  have h : (f ∈ᴮ bSet.functions X Y) = bSet.is_function X Y f :=
    le_antisymm (bSet.mem_functions_iff.mp le_rfl) (bSet.mem_functions_iff.mpr le_rfl)
  rw [namedBorelConcepts_mem,h]

/-- First-order membership in the full named Borel hypothesis class,
with the ordinary internal function carrier provided as its third port. -/
def namedBorelConceptFormula : bounded_formula L_ZFC 5 :=
  bd_and (mem' (v 0) (v 2)) (PaperFormula.instantiate conceptMeasurableFormula
    (DVec.cons (v 0) (DVec.cons (v 1) (DVec.cons (v 3) (DVec.cons (v 4) DVec.nil)))))

theorem namedBorelConceptFormula_realize (X Y GX GY f : V B) :
    boolean_realize_bounded_formula
      (DVec.cons f (DVec.cons X (DVec.cons (bSet.functions X Y)
        (DVec.cons (generatedBorelName X GX) (DVec.cons (generatedBorelName Y GY) DVec.nil)))))
      namedBorelConceptFormula DVec.nil = (f ∈ᴮ namedBorelConcepts X Y GX GY) := by
  rw [namedBorelConcepts_mem]
  simp only [namedBorelConceptFormula,PaperFormula.realize_instantiate,DVec.map,conceptMeasurableFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,DVec.nth]

#print axioms namedBorelConcepts_mem_function
#print axioms namedBorelConceptFormula_realize

end A4CH
