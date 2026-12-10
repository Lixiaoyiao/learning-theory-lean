import A4FirstOrderDedekindCuts
import A4FirstOrderRationalOrder
import A4FirstOrderNaturalSemiringBinder

/-! The rational carrier and strict order are uniquely specified
internally, so rounded real cuts require no arithmetic parameters. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private addName mulName from A4FirstOrderNaturalNumberCodes
open private checkOrderedPair from A4FirstOrderRationalOrder

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- The original checked rational order has the usual strict comparison
on checked tags in every Boolean-valued model. -/
theorem canonicalRationalOrder_tags (a b : ℚ) :
    (bSet.pair (rationalTag a : bSet B) (rationalTag b) ∈ᴮ bSet.check rationalStrictOrderTable) =
      if a < b then ⊤ else ⊥ := by
  let O : bSet B := bSet.check rationalStrictOrderTable
  have hEntry (p : {p : ℚ × ℚ // p.1 < p.2}) :
      O.func p = bSet.pair (rationalTag p.val.1) (rationalTag p.val.2) := checkOrderedPair _ _
  rw [bSet.mem_unfold]
  change (⨆ p : {p : ℚ × ℚ // p.1 < p.2}, (⊤ : B) ⊓
    (bSet.pair (rationalTag a) (rationalTag b) =ᴮ O.func p)) = _
  simp only [hEntry,top_inf_eq]
  by_cases h : a < b
  · rw [if_pos h]
    exact le_antisymm le_top (le_iSup_of_le ⟨(a,b),h⟩ bSet.bv_refl)
  · rw [if_neg h]
    apply le_antisymm (iSup_le fun p => ?_) bot_le
    have he := bSet.pair_eq_pair_iff.mp
      (le_rfl : (bSet.pair (rationalTag a : bSet B) (rationalTag b) =ᴮ
        bSet.pair (rationalTag p.val.1) (rationalTag p.val.2)) ≤ _)
    by_cases ha : a = p.val.1
    · have hb : b ≠ p.val.2 := fun hb => h (by simpa only [← ha,← hb] using p.property)
      exact he.2.trans_eq (modelRationalNameTag_neq hb)
    · exact he.1.trans_eq (modelRationalNameTag_neq ha)

/-- Defines the checked rational carrier without free arithmetic graphs. -/
def boundRationalCarrierFormula : F 1 :=
  bindNaturalSemiring
    (PaperFormula.instantiate rationalCarrierFormula (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil))))

theorem boundRationalCarrierFormula_realize (Q : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons Q .nil) boundRationalCarrierFormula DVec.nil =
      (Q =ᴮ modelRationalNameCarrier B) := by
  simp only [boundRationalCarrierFormula,bindNaturalSemiring_realize,PaperFormula.realize_instantiate,
    DVec.map,boolean_realize_bounded_term,DVec.nth,rationalCarrierFormula_realize]

/-- Defines the checked rational order without free arithmetic graphs. -/
def boundRationalOrderFormula : F 1 :=
  bindNaturalSemiring
    (PaperFormula.instantiate rationalOrderGraphFormula (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil))))

theorem boundRationalOrderFormula_realize (L : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons L .nil) boundRationalOrderFormula DVec.nil =
      (L =ᴮ bSet.check rationalStrictOrderTable) := by
  simp only [boundRationalOrderFormula,bindNaturalSemiring_realize,PaperFormula.realize_instantiate,
    DVec.map,boolean_realize_bounded_term,DVec.nth,rationalOrderGraphFormula_realize]

private def orderFirstRoundedCutCarrier : F 3 :=
  PaperFormula.instantiate A4RealFormula.roundedCutCarrierFormula
    (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil)))

private def roundedCutCarrierWithRationals : F 2 :=
  bd_ex (bd_and (PaperFormula.instantiate boundRationalOrderFormula (.cons (v 0) .nil))
    orderFirstRoundedCutCarrier)

private theorem roundedCutCarrierWithRationals_realize (R : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameCarrier B) (.cons R .nil)) roundedCutCarrierWithRationals DVec.nil =
      (R =ᴮ roundedCutCarrier B) := by
  let L : bSet B := bSet.check rationalStrictOrderTable
  let data := DVec.cons (modelRationalNameCarrier B) (.cons R .nil)
  have he := B_ext_left_realize_bounded_formula orderFirstRoundedCutCarrier data
  have hc : boolean_realize_bounded_formula (S := V B) (.cons L data)
      orderFirstRoundedCutCarrier DVec.nil = (R =ᴮ roundedCutCarrier B) := by
    simp only [orderFirstRoundedCutCarrier,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,
      DVec.nth,data]
    exact A4RealFormula.roundedCutCarrierFormula_realize R L canonicalRationalOrder_tags
  simp only [roundedCutCarrierWithRationals,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,boundRationalOrderFormula_realize,V_exists]
  rw [← hc]
  exact le_antisymm (iSup_le fun O => he O L) (le_iSup_of_le L (le_inf (le_top.trans bSet.bv_refl) le_rfl))

/-- A first-order characterization of the rounded-cut carrier with no
external rational carrier or order arguments. -/
def boundRoundedCutCarrierFormula : F 1 :=
  bd_ex (bd_and (PaperFormula.instantiate boundRationalCarrierFormula (.cons (v 0) .nil))
    roundedCutCarrierWithRationals)

theorem boundRoundedCutCarrierFormula_realize (R : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons R .nil) boundRoundedCutCarrierFormula DVec.nil =
      (R =ᴮ roundedCutCarrier B) := by
  have he := B_ext_left_realize_bounded_formula roundedCutCarrierWithRationals (DVec.cons R DVec.nil)
  simp only [boundRoundedCutCarrierFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,boundRationalCarrierFormula_realize,V_exists]
  rw [← roundedCutCarrierWithRationals_realize]
  exact le_antisymm (iSup_le fun Q => he Q (modelRationalNameCarrier B))
    (le_iSup_of_le (modelRationalNameCarrier B) (le_inf (le_top.trans bSet.bv_refl) le_rfl))

#print axioms boundRoundedCutCarrierFormula_realize

end A4NaturalFormula
