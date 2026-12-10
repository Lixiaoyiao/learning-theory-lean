import A4FirstOrderDedekindProduct

/-! First-order rational scaling of Dedekind cuts. A positive scalar
pulls each queried bit back by exact division. Nonpositive scalars
produce the checked zero cut, as in the existing arithmetic. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private truth from A4LearningCutFormula
open private exRat exRat_realize from A4RiskSeriesRepeatArithmetic
open private addName mulName natZero_eq_empty truth_compl from A4FirstOrderNaturalNumberCodes
open private castNatFormula from A4FirstOrderClippedMargin
open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def scaleBitWithZero : F 7 :=
  let positive : F 7 := PaperFormula.instantiate rationalLTCodeFormula
    (.cons (v 3) (.cons (v 1) (.cons (v 5) (.cons (v 6) .nil))))
  let belowZero : F 7 := PaperFormula.instantiate rationalLTCodeFormula
    (.cons (v 0) (.cons (v 3) (.cons (v 5) (.cons (v 6) .nil))))
  let predecessor : F 8 := PaperFormula.instantiate rationalProductCodeFormula
    (.cons (v 2) (.cons (v 0) (.cons (v 1) (.cons (v 6) (.cons (v 7) .nil)))))
  bd_or (bd_and positive (exRat (v 4) (bd_and (mem' (v 0) (v 3)) predecessor)))
    (bd_and (bd_not positive) belowZero)

private def scaleBitWitness (q a : ℚ) (C : bSet B) : B :=
  ⨆ x : ℚ, (rationalTag x ∈ᴮ C) ⊓ truth (a*x = q)

private theorem scaleBitWitness_eq {a : ℚ} (ha : 0 < a) (q : ℚ) (C : bSet B) :
    scaleBitWitness q a C = (rationalTag (q/a) ∈ᴮ C) := by
  unfold scaleBitWitness
  apply le_antisymm
  · apply iSup_le
    intro x
    by_cases h : a*x = q
    · have hx : x = q/a := (eq_div_iff ha.ne').mpr (by rwa [mul_comm])
      subst x
      rw [truth,if_pos h,inf_top_eq]
    · rw [truth,if_neg h,inf_bot_eq]
      exact bot_le
  · have hq : a*(q/a) = q := by rw [mul_comm,div_mul_cancel₀ _ ha.ne']
    exact le_iSup_of_le (q/a) (le_inf le_rfl (by rw [truth,if_pos hq]; exact le_top))

private def scaleBitValue (q a z : ℚ) (C : bSet B) : B :=
  ((truth (z<a) : B) ⊓ scaleBitWitness q a C) ⊔ ((truth (¬ z<a) : B) ⊓ truth (q<z))

private theorem scaleBitWithZero_realize (q a z : ℚ) (C : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameTag q) (.cons (modelRationalNameTag a) (.cons C (.cons (modelRationalNameTag z)
        (.cons (modelRationalNameCarrier B) (.cons (addName B) (.cons (mulName B) .nil)))))))
      scaleBitWithZero DVec.nil = scaleBitValue q a z C := by
  simp only [scaleBitWithZero,exRat_realize,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_not,boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,DVec.nth,rationalProductCodeFormula_tags,rationalLTCodeFormula_tags,
    truth_compl,scaleBitValue,scaleBitWitness]

private def scaleLowerBitFormula : F 6 :=
  let zeroTag : F 7 := PaperFormula.instantiate castNatFormula
    (.cons ∅' (.cons (v 0) (.cons (v 5) (.cons (v 6) .nil))))
  let bit : F 7 := PaperFormula.instantiate scaleBitWithZero
    (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 0) (.cons (v 4) (.cons (v 5) (.cons (v 6) .nil)))))))
  exRat (v 3) (bd_and zeroTag bit)

private theorem scaleLowerBitFormula_realize (q a : ℚ) (C : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameTag q) (.cons (modelRationalNameTag a) (.cons C
        (.cons (modelRationalNameCarrier B) (.cons (addName B) (.cons (mulName B) .nil))))))
      scaleLowerBitFormula DVec.nil = (rationalTag q ∈ᴮ scaleCut a C) := by
  simp only [scaleLowerBitFormula,exRat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,
    boolean_realize_bounded_term_emptyset',natZero_eq_empty,castNatFormula_tags,scaleBitWithZero_realize]
  have hz : (⨆ z : ℚ, (truth (z = ((0 : ℕ) : ℚ)) : B) ⊓ scaleBitValue q a z C) =
      scaleBitValue q a 0 C := by
    apply le_antisymm
    · apply iSup_le
      intro z
      by_cases h : z = 0
      · subst z
        exact inf_le_right
      · rw [truth,if_neg (by exact h),bot_inf_eq]
        exact bot_le
    · apply le_iSup_of_le (0 : ℚ)
      have h : (truth ((0 : ℚ) = ((0 : ℕ) : ℚ)) : B) = ⊤ := by simp [truth]
      rw [h,top_inf_eq]
  rw [hz]
  by_cases ha : 0 < a
  · rw [scaleCut_mem ha,scaleBitValue,scaleBitWitness_eq ha]
    simp [truth,ha]
  · rw [scaleCut,if_neg ha,checkedCut_mem,scaleBitValue]
    simp [truth,ha]

private def scaleMemberFormula : F 6 :=
  let lower : F 7 := PaperFormula.instantiate scaleLowerBitFormula
    (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 6) .nil))))))
  exRat (v 3) (bd_and (bd_equal (v 1) (v 0)) lower)

private theorem scaleMemberFormula_realize (z : bSet B) (a : ℚ) (C : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons (modelRationalNameTag a) (.cons C (.cons (modelRationalNameCarrier B)
        (.cons (addName B) (.cons (mulName B) .nil))))))
      scaleMemberFormula DVec.nil = (z ∈ᴮ scaleCut a C) := by
  simp only [scaleMemberFormula,exRat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_eq,scaleLowerBitFormula_realize]
  have h (w : ℚ → B) :
      (⨆ q : ℚ, (z =ᴮ rationalTag q) ⊓ (rationalTag q ∈ᴮ cutName w)) = (z ∈ᴮ cutName w) := by
    conv_rhs => rw [bSet.mem_unfold]
    change (⨆ q : ℚ, (z =ᴮ rationalTag q) ⊓ (rationalTag q ∈ᴮ cutName w)) =
      ⨆ q : ℚ, w q ⊓ (z =ᴮ rationalTag q)
    exact iSup_congr fun q => by rw [cutName_mem,inf_comm]
  by_cases ha : 0 < a
  · rw [scaleCut,if_pos ha]
    exact h _
  · rw [scaleCut,if_neg ha]
    exact h _

private def scaleWithRationalsFormula : F 6 :=
  bd_all (bd_biimp (mem' (v 0) (v 6))
    (PaperFormula.instantiate scaleMemberFormula
      (.cons (v 0) (.cons (v 4) (.cons (v 5) (.cons (v 1) (.cons (v 3) (.cons (v 2) .nil))))))))

private theorem scaleWithRationalsFormula_realize (a : ℚ) (C E : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameCarrier B) (.cons (mulName B) (.cons (addName B)
        (.cons (modelRationalNameTag a) (.cons C (.cons E .nil))))))
      scaleWithRationalsFormula DVec.nil = (E =ᴮ scaleCut a C) := by
  simp only [scaleWithRationalsFormula,bd_biimp,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,scaleMemberFormula_realize]
  exact forall_iff_mem_eq _ _

private def scaleWithArithmeticFormula : F 5 :=
  bd_ex (bd_and
    (PaperFormula.instantiate rationalCarrierFormula (.cons (v 0) (.cons (v 2) (.cons (v 1) .nil))))
    scaleWithRationalsFormula)

/-- Exact cut scaling by a checked rational tag. The output is the third
argument; the scalar is the first. The arithmetic is bound internally. -/
def dedekindScaleFormula : F 3 := bindNaturalSemiring scaleWithArithmeticFormula

theorem dedekindScaleFormula_realize (a : ℚ) (C E : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons (modelRationalNameTag a) (.cons C (.cons E .nil)))
      dedekindScaleFormula DVec.nil = (E =ᴮ scaleCut a C) := by
  change boolean_realize_bounded_formula (S := V B)
    (.cons (modelRationalNameTag a) (.cons C (.cons E .nil)))
    (bindNaturalSemiring scaleWithArithmeticFormula) DVec.nil = _
  rw [bindNaturalSemiring_realize]
  let data := DVec.cons (mulName B) (.cons (addName B) (.cons (modelRationalNameTag a) (.cons C (.cons E .nil))))
  have he := B_ext_left_realize_bounded_formula scaleWithRationalsFormula data
  simp only [scaleWithArithmeticFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,rationalCarrierFormula_realize,V_exists]
  rw [← scaleWithRationalsFormula_realize]
  exact le_antisymm (iSup_le fun Q => he Q (modelRationalNameCarrier B))
    (le_iSup_of_le (modelRationalNameCarrier B) (le_inf (le_top.trans bSet.bv_refl) le_rfl))

#print axioms dedekindScaleFormula_realize

end A4NaturalFormula
