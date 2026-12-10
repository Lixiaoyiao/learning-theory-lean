import A4FirstOrderWholeMeshFloor
import A4RiskSeriesRepeatArithmetic

/-! The whole canonical strict real-to-rational comparison table. -/

open Fol Lattice A4BooleanReal A4RealFormula
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private exRat exRat_realize from A4RiskSeriesRepeatArithmetic
open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def realRationalLessEntryFormula : F 4 :=
  let tag : F 6 := bd_equal (v 2) (pair' (v 1) (v 0))
  let cmp : F 6 := PaperFormula.instantiate realRationalLessFormula
    (.cons (v 1) (.cons (v 0) (.cons (v 3) (.cons (v 5) (.cons (v 4) .nil)))))
  bd_ex (exRat (v 4) (bd_and tag cmp))

private theorem realRationalLessEntryFormula_realize (z : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons (roundedCutCarrier B) (.cons (bSet.check rationalStrictOrderTable)
        (.cons (modelRationalNameCarrier B) .nil))))
      realRationalLessEntryFormula DVec.nil = (z ∈ᴮ modelRealRationalLessGraph B) := by
  simp only [realRationalLessEntryFormula,boolean_realize_bounded_formula_ex,exRat_realize,
    boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_eq,V_exists,
    realRationalLessFormula_realize_checked _ _ _ canonicalRationalOrder_tags]
  let G := modelRealRationalLessGraph B
  let R := roundedCutCarrier B
  change (⨆ C : bSet B, ⨆ q : ℚ, (z =ᴮ bSet.pair C (rationalTag q)) ⊓
    (bSet.pair C (rationalTag q) ∈ᴮ G)) = (z ∈ᴮ G)
  apply le_antisymm
  · apply iSup_le
    intro C
    apply iSup_le
    intro q
    exact bSet.mem_congr (bSet.bv_symm inf_le_left) bSet.bv_refl inf_le_right
  · rw [bSet.mem_unfold]
    change (⨆ i : ℚ × R.type, G.bval i ⊓ (z =ᴮ G.func i)) ≤ _
    apply iSup_le
    intro i
    have hg : G.bval i ⊓ (z =ᴮ G.func i) ≤ G.func i ∈ᴮ G :=
      bSet.mem_mk'' (x := G) (a := i) inf_le_left
    exact le_iSup_of_le (R.func i.2) (le_iSup_of_le i.1 (le_inf inf_le_right hg))

private def realRationalLessWithData : F 4 :=
  bd_all (bd_biimp (mem' (v 0) (v 4))
    (PaperFormula.instantiate realRationalLessEntryFormula (.cons (v 0) (.cons (v 1) (.cons (v 2) (.cons (v 3) .nil))))))

/-- The complete strict comparison graph on real cuts and rational
tags. Its only free variable is the proposed graph. -/
def modelRealRationalLessGraphFormula : F 1 :=
  bindFirstName boundRationalCarrierFormula
    (bindFirstName boundRationalOrderFormula (bindFirstName boundRoundedCutCarrierFormula realRationalLessWithData))

theorem modelRealRationalLessGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G .nil)
      modelRealRationalLessGraphFormula DVec.nil = (G =ᴮ modelRealRationalLessGraph B) := by
  unfold modelRealRationalLessGraphFormula
  rw [bindFirstName_realize _ _ _ _ boundRationalCarrierFormula_realize,
    bindFirstName_realize _ _ _ _ boundRationalOrderFormula_realize,
    bindFirstName_realize _ _ _ _ boundRoundedCutCarrierFormula_realize]
  simp only [realRationalLessWithData,bd_biimp,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,realRationalLessEntryFormula_realize]
  exact forall_iff_mem_eq _ _

#print axioms modelRealRationalLessGraphFormula_realize

end A4NaturalFormula
