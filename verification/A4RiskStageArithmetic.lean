import A4RiskStageValidation
import A4CHCanonicalAtomicArithmetic
import A4FirstOrderGridLessGraph
import A4FirstOrderRealRationalLessGraph

/-! Exact first-order validation of the arithmetic names in a risk
stage. The indices are the twenty-three risk-stage field positions. -/

open Fol Lattice A4SectionRisk A4BooleanReal A4NaturalFormula A4CH
open scoped bSet Flypitch

noncomputable section
namespace A4RiskSeries

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n

private def arithmeticFieldList : List (Fin 23) :=
  [11,12,13,15,16,17,18,19,20,21,22]

/-- The positions of the arithmetic names in a risk-stage row. -/
def arithmeticFields : Finset (Fin 23) := arithmeticFieldList.toFinset

theorem mem_arithmeticFields (i : Fin 23) :
    i ∈ arithmeticFields ↔ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨
      i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by
  simp [arithmeticFields,arithmeticFieldList]

private def fieldSpec (i : Fin 23) : F 1 :=
  match i.val with
  | 11 => boundRationalCarrierFormula
  | 12 => boundRoundedCutCarrierFormula
  | 13 => modelRealRationalLessGraphFormula
  | 15 => modelFloorGraphFormula
  | 16 => natLEGraphFormula
  | 17 => natSuccGraphFormula
  | 18 => modelWeightedAddGraphFormula
  | 20 => realZeroFormula
  | 21 => boundRationalOrderFormula
  | 22 => modelGridLessGraphFormula
  | _ => natZeroFormula

/-- The canonical name specified at an arithmetic field position. -/
def canonicalArithmeticField (B : Type) [NontrivialCompleteBooleanAlgebra B] (i : Fin 23) : bSet B :=
  match i.val with
  | 11 => modelRationalNameCarrier B
  | 12 => roundedCutCarrier B
  | 13 => modelRealRationalLessGraph B
  | 15 => modelFloorGraph B
  | 16 => modelNatLEGraph B
  | 17 => modelNatSuccGraph B
  | 18 => modelWeightedAddGraph B
  | 20 => checkedCut 0
  | 21 => bSet.check rationalStrictOrderTable
  | 22 => modelGridLessGraph B
  | _ => bSet.of_nat 0

set_option maxHeartbeats 900000 in
private theorem fieldSpec_realize (i : Fin 23) (x : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons x .nil) (fieldSpec i) DVec.nil =
      (x =ᴮ canonicalArithmeticField B i) := by
  fin_cases i
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact natZeroFormula_realize x
  · exact boundRationalCarrierFormula_realize x
  · exact boundRoundedCutCarrierFormula_realize x
  · exact modelRealRationalLessGraphFormula_realize x
  · exact natZeroFormula_realize x
  · exact modelFloorGraphFormula_realize x
  · exact natLEGraphFormula_realize x
  · exact natSuccGraphFormula_realize x
  · exact modelWeightedAddGraphFormula_realize x
  · exact natZeroFormula_realize x
  · exact realZeroFormula_realize x
  · exact boundRationalOrderFormula_realize x
  · exact modelGridLessGraphFormula_realize x

private def fieldAt (i : Fin 23) : F 23 :=
  PaperFormula.instantiate (fieldSpec i) (.cons (bd_var i) .nil)

private theorem fieldAt_realize (i : Fin 23) (xs : DVec (bSet B) 23) :
    boolean_realize_bounded_formula (S := V B) xs (fieldAt i) DVec.nil =
      (xs.nth' i =ᴮ canonicalArithmeticField B i) := by
  rw [fieldAt,PaperFormula.realize_instantiate]
  exact fieldSpec_realize i (xs.nth' i)

private def fieldsConjunction (is : List (Fin 23)) : F 23 :=
  is.foldr (fun i p => bd_and (fieldAt i) p) (bd_not bd_falsum)

/-- Validates exactly the arithmetic fields of a row. Its free variables
are in the order of `ModelRiskCutNames.arguments` before the threshold. -/
def riskStageArithmeticFormula : F 23 := fieldsConjunction arithmeticFieldList

/-- The Boolean value tests the arithmetic fields by equality of names. -/
def riskStageArithmeticValue (xs : DVec (bSet B) 23) : B :=
  ⨅ i : Fin 23, ⨅ _ : i ∈ arithmeticFields, xs.nth' i =ᴮ canonicalArithmeticField B i

private theorem fieldsConjunction_realize {G : B} (xs : DVec (bSet B) 23) (is : List (Fin 23)) :
    G ≤ boolean_realize_bounded_formula (S := V B) xs (fieldsConjunction is) DVec.nil ↔
      ∀ i : Fin 23, i ∈ is → G ≤ xs.nth' i =ᴮ canonicalArithmeticField B i := by
  induction is with
  | nil =>
    change G ≤ boolean_realize_bounded_formula (S := V B) xs (bd_not bd_falsum) DVec.nil ↔ _
    rw [boolean_realize_bounded_formula_not]
    change G ≤ (⊥ : B)ᶜ ↔ _
    simp
  | cons i is ih =>
    change G ≤ boolean_realize_bounded_formula (S := V B) xs
      (bd_and (fieldAt i) (fieldsConjunction is)) DVec.nil ↔ _
    rw [boolean_realize_bounded_formula_and,fieldAt_realize,le_inf_iff,ih]
    constructor
    · rintro ⟨hHere,hRest⟩ j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hHere
      · exact hRest j hj
    · intro h
      exact ⟨h i List.mem_cons_self,fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

theorem riskStageArithmeticFormula_realize (xs : DVec (bSet B) 23) :
    boolean_realize_bounded_formula (S := V B) xs riskStageArithmeticFormula DVec.nil =
      riskStageArithmeticValue xs := by
  unfold riskStageArithmeticFormula riskStageArithmeticValue
  apply le_antisymm
  · apply le_iInf
    intro i
    apply le_iInf
    intro hi
    exact (fieldsConjunction_realize xs arithmeticFieldList).mp le_rfl i (List.mem_toFinset.mp hi)
  · apply (fieldsConjunction_realize xs arithmeticFieldList).mpr
    intro i hi
    exact (iInf_le _ i).trans (iInf_le _ (List.mem_toFinset.mpr hi))

/-- On the arithmetic positions, the existing atomic grid installs the
same names as the independent first-order specifications. -/
theorem canonicalArithmeticField_eq_atomicGridNames (ref : ModelRiskCutNames B)
    (hRealRatLess : ref.realRatLess = modelRealRationalLessGraph B)
    (i : Fin 23) (hi : i ∈ arithmeticFields) :
    (⊤ : B) ≤ canonicalArithmeticField B i =ᴮ (stageFields (atomicGridNames ref)).nth' i := by
  rcases (mem_arithmeticFields i).mp hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · change (⊤ : B) ≤ modelRealRationalLessGraph B =ᴮ ref.realRatLess
    rw [hRealRatLess]
    exact bSet.bv_refl
  · exact bSet.bv_refl
  · change (⊤ : B) ≤ modelNatLEGraph B =ᴮ (atomicGridNames ref).natOrder
    rw [atomicGridNames_natOrder_eq]
    exact bSet.bv_refl
  · exact bSet.bv_symm (atomicGridNames_succ_eq ref)
  · exact bSet.bv_refl
  · exact bSet.bv_refl
  · exact bSet.bv_symm (atomicGridNames_realZero_eq ref)
  · change (⊤ : B) ≤ bSet.check rationalStrictOrderTable =ᴮ (atomicGridNames ref).ratLess
    rw [atomicGridNames_ratLess_eq]
    exact bSet.bv_refl
  · exact bSet.bv_refl

theorem riskStageArithmeticFormula_eq_atomicGridNames (ref : ModelRiskCutNames B)
    (hRealRatLess : ref.realRatLess = modelRealRationalLessGraph B)
    (xs : DVec (bSet B) 23) :
    boolean_realize_bounded_formula (S := V B) xs riskStageArithmeticFormula DVec.nil =
      ⨅ i : Fin 23, ⨅ _ : i ∈ arithmeticFields, xs.nth' i =ᴮ (stageFields (atomicGridNames ref)).nth' i := by
  rw [riskStageArithmeticFormula_realize]
  unfold riskStageArithmeticValue
  refine iInf_congr fun i => iInf_congr fun hi => ?_
  have h := canonicalArithmeticField_eq_atomicGridNames ref hRealRatLess i hi
  exact le_antisymm (bSet.bv_trans le_rfl (le_top.trans h))
    (bSet.bv_trans le_rfl (bSet.bv_symm (le_top.trans h)))

theorem riskStageArithmeticFormula_iff_atomicGridNames (ref : ModelRiskCutNames B)
    (hRealRatLess : ref.realRatLess = modelRealRationalLessGraph B)
    (xs : DVec (bSet B) 23) {G : B} :
    G ≤ boolean_realize_bounded_formula (S := V B) xs riskStageArithmeticFormula DVec.nil ↔
      ∀ i : Fin 23, i ∈ arithmeticFields → G ≤ xs.nth' i =ᴮ (stageFields (atomicGridNames ref)).nth' i := by
  rw [riskStageArithmeticFormula_eq_atomicGridNames ref hRealRatLess xs]
  simp only [le_iInf_iff]

/-- The actual canonical row satisfies the arithmetic validator. -/
theorem atomicGridNames_satisfies_riskStageArithmeticFormula (ref : ModelRiskCutNames B)
    (hRealRatLess : ref.realRatLess = modelRealRationalLessGraph B) :
    (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B) (stageFields (atomicGridNames ref))
      riskStageArithmeticFormula DVec.nil :=
  (riskStageArithmeticFormula_iff_atomicGridNames ref hRealRatLess _).mpr fun _ _ => bSet.bv_refl

#print axioms riskStageArithmeticFormula_realize
#print axioms riskStageArithmeticFormula_eq_atomicGridNames
#print axioms riskStageArithmeticFormula_iff_atomicGridNames

end A4RiskSeries
