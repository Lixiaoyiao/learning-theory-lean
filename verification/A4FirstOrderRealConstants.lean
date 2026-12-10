import A4FirstOrderBoundRoundedCutCarrier
import A4FirstOrderPrincipalCuts

/-! Rational principal cuts with all scalar data bound, and their
parameter-free specializations to real zero and real one. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- Finite ordinal written using the empty set and the successor formula. -/
def numeralFormula : ℕ → F 1
  | 0 => natZeroFormula
  | n+1 => bd_ex (bd_and
      (PaperFormula.instantiate (numeralFormula n) (.cons (v 0) .nil)) natSuccFormula)

theorem numeralFormula_realize (n : ℕ) (x : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons x .nil) (numeralFormula n) DVec.nil =
      (x =ᴮ bSet.of_nat n) := by
  induction n generalizing x with
  | zero => exact natZeroFormula_realize x
  | succ n ih =>
    simp only [numeralFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
      PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,
      V_exists,natSuccFormula_realize,ih]
    rw [bSet.check_succ_eq_succ_check (n := n)]
    apply le_antisymm
    · apply iSup_le
      intro y
      exact bSet.bv_trans inf_le_right (bSet.B_congr_succ inf_le_left)
    · exact le_iSup_of_le (bSet.of_nat n) (le_inf (le_top.trans bSet.bv_refl) le_rfl)

private def orderFirstPrincipal : F 4 :=
  PaperFormula.instantiate A4RealFormula.rationalPrincipalCutFormula
    (.cons (v 2) (.cons (v 3) (.cons (v 1) (.cons (v 0) .nil))))

private def principalCutWithRationals : F 3 :=
  bd_ex (bd_and (PaperFormula.instantiate boundRationalOrderFormula (.cons (v 0) .nil))
    orderFirstPrincipal)

private theorem principalCutWithRationals_realize (C : bSet B) (q : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameCarrier B) (.cons C (.cons (rationalTag q) .nil)))
      principalCutWithRationals DVec.nil = (C =ᴮ checkedCut q) := by
  let L : bSet B := bSet.check rationalStrictOrderTable
  let args := DVec.cons (modelRationalNameCarrier B) (.cons C (.cons (rationalTag q) .nil))
  have he := B_ext_left_realize_bounded_formula orderFirstPrincipal args
  have hc : boolean_realize_bounded_formula (S := V B) (.cons L args)
      orderFirstPrincipal DVec.nil = (C =ᴮ checkedCut q) := by
    simp only [orderFirstPrincipal,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,args]
    exact A4RealFormula.rationalPrincipalCutFormula_realize C L q canonicalRationalOrder_tags
  simp only [principalCutWithRationals,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,boundRationalOrderFormula_realize,V_exists]
  rw [← hc]
  exact le_antisymm (iSup_le fun O => he O L) (le_iSup_of_le L (le_inf (le_top.trans bSet.bv_refl) le_rfl))

/-- The cut named by the first argument is the principal cut whose
rational tag is the second argument. -/
def boundPrincipalCutFormula : F 2 :=
  bd_ex (bd_and (PaperFormula.instantiate boundRationalCarrierFormula (.cons (v 0) .nil))
    principalCutWithRationals)

theorem boundPrincipalCutFormula_realize (C : bSet B) (q : ℚ) :
    boolean_realize_bounded_formula (S := V B) (.cons C (.cons (rationalTag q) .nil))
      boundPrincipalCutFormula DVec.nil = (C =ᴮ checkedCut q) := by
  let args := DVec.cons C (.cons (rationalTag q) .nil)
  have he := B_ext_left_realize_bounded_formula principalCutWithRationals args
  simp only [boundPrincipalCutFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,
    boundRationalCarrierFormula_realize,V_exists]
  rw [← principalCutWithRationals_realize]
  exact le_antisymm (iSup_le fun Q => he Q (modelRationalNameCarrier B))
    (le_iSup_of_le (modelRationalNameCarrier B) (le_inf (le_top.trans bSet.bv_refl) le_rfl))

private def tagFirstPrincipal : F 2 :=
  PaperFormula.instantiate boundPrincipalCutFormula (.cons (v 1) (.cons (v 0) .nil))

/-- Defines one principal cut, with its rational tag supplied as a
finite ordinal inside the formula. -/
def literalPrincipalCutFormula (q : ℚ) : F 1 :=
  bd_ex (bd_and (PaperFormula.instantiate (numeralFormula (Encodable.encode q)) (.cons (v 0) .nil))
    tagFirstPrincipal)

theorem literalPrincipalCutFormula_realize (C : bSet B) (q : ℚ) :
    boolean_realize_bounded_formula (S := V B) (.cons C .nil)
      (literalPrincipalCutFormula q) DVec.nil = (C =ᴮ checkedCut q) := by
  let a : bSet B := rationalTag q
  have he := B_ext_left_realize_bounded_formula tagFirstPrincipal (DVec.cons C DVec.nil)
  have hc : boolean_realize_bounded_formula (S := V B) (.cons a (.cons C .nil)) tagFirstPrincipal DVec.nil =
      (C =ᴮ checkedCut q) := by
    simp only [tagFirstPrincipal,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,a,
      boundPrincipalCutFormula_realize]
  simp only [literalPrincipalCutFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,numeralFormula_realize,V_exists]
  rw [← hc]
  change (⨆ r : bSet B, (r =ᴮ a) ⊓ _) =
    boolean_realize_bounded_formula (S := V B) (.cons a (.cons C .nil)) tagFirstPrincipal DVec.nil
  exact le_antisymm (iSup_le fun r => he r a) (le_iSup_of_le a (le_inf (le_top.trans bSet.bv_refl) le_rfl))

def realZeroFormula : F 1 := literalPrincipalCutFormula 0

def realOneFormula : F 1 := literalPrincipalCutFormula 1

theorem realZeroFormula_realize (C : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons C .nil) realZeroFormula DVec.nil = (C =ᴮ checkedCut 0) :=
  literalPrincipalCutFormula_realize C 0

theorem realOneFormula_realize (C : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons C .nil) realOneFormula DVec.nil = (C =ᴮ checkedCut 1) :=
  literalPrincipalCutFormula_realize C 1

#print axioms realZeroFormula_realize
#print axioms realOneFormula_realize

end A4NaturalFormula
