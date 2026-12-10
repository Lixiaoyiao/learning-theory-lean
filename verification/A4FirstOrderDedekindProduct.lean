import A4FirstOrderDedekindAddition
import A4CHNamedRectangleMassFormula

/-! First-order nonnegative Dedekind multiplication. A nonnegative lower
bit has strictly positive lower witnesses in both factors. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private truth truth_inf truth_iSup from A4LearningCutFormula
open private exRat exRat_realize from A4RiskSeriesRepeatArithmetic
open private addName mulName natZero_eq_empty from A4FirstOrderNaturalNumberCodes
open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic
open private castNatFormula castNatFormula_checked from A4FirstOrderClippedMargin

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

theorem rationalProductCodeFormula_tags (p q r : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameTag p) (.cons (modelRationalNameTag q) (.cons (modelRationalNameTag r)
        (.cons (addName B) (.cons (mulName B) .nil)))))
      rationalProductCodeFormula DVec.nil = truth (p*q = r) := by
  change boolean_realize_bounded_formula (S := V B)
    (.cons (bSet.of_nat (Encodable.encode p)) (.cons (bSet.of_nat (Encodable.encode q))
      (.cons (bSet.of_nat (Encodable.encode r)) (.cons (addName B) (.cons (mulName B) .nil)))))
    rationalProductCodeFormula DVec.nil = _
  rw [rationalProductCodeFormula_checked]
  congr 1
  apply propext
  constructor
  · rintro ⟨p',q',r',hp,hq,hr,h⟩
    rw [Encodable.encode_injective hp,Encodable.encode_injective hq,Encodable.encode_injective hr]
    exact h
  · intro h
    exact ⟨p,q,r,rfl,rfl,rfl,h⟩

theorem castNatFormula_tags (n : ℕ) (p : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat n) (.cons (modelRationalNameTag p)
        (.cons (addName B) (.cons (mulName B) .nil))))
      castNatFormula DVec.nil = truth (p = (n : ℚ)) := by
  change boolean_realize_bounded_formula (S := V B)
    (.cons (bSet.of_nat n) (.cons (bSet.of_nat (Encodable.encode p))
      (.cons (addName B) (.cons (mulName B) .nil))))
    castNatFormula DVec.nil = _
  rw [castNatFormula_checked]
  congr 1
  exact propext ⟨fun h => Encodable.encode_injective h, fun h => congrArg Encodable.encode h⟩

private def positiveProductBitWithZero : F 7 :=
  let aPositive : F 10 := PaperFormula.instantiate rationalLTCodeFormula
    (.cons (v 6) (.cons (v 2) (.cons (v 8) (.cons (v 9) .nil))))
  let bPositive : F 10 := PaperFormula.instantiate rationalLTCodeFormula
    (.cons (v 6) (.cons (v 1) (.cons (v 8) (.cons (v 9) .nil))))
  let product : F 10 := PaperFormula.instantiate rationalProductCodeFormula
    (.cons (v 2) (.cons (v 1) (.cons (v 0) (.cons (v 8) (.cons (v 9) .nil)))))
  let below : F 10 := PaperFormula.instantiate rationalLTCodeFormula
    (.cons (v 3) (.cons (v 0) (.cons (v 8) (.cons (v 9) .nil))))
  exRat (v 4) (exRat (v 5) (exRat (v 6)
    (bd_and (mem' (v 2) (v 4)) (bd_and (mem' (v 1) (v 5))
      (bd_and aPositive (bd_and bPositive (bd_and product below)))))))

private theorem productCutWitness (a b q : ℚ) :
    (⨆ s : ℚ, (truth (a*b = s) : B) ⊓ truth (q < s)) = truth (q < a*b) := by
  simp only [truth_inf,truth_iSup]
  congr 1
  exact propext ⟨fun ⟨s,h,hs⟩ => h.symm ▸ hs,fun h => ⟨a*b,rfl,h⟩⟩

private def positiveProductBit (C D : bSet B) (z q : ℚ) : B :=
  ⨆ ab : {ab : ℚ × ℚ // z < ab.1 ∧ z < ab.2 ∧ q < ab.1*ab.2},
    (rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D)

private theorem positiveProductBitWithZero_realize (q z : ℚ) (C D : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameTag q) (.cons C (.cons D (.cons (modelRationalNameTag z)
        (.cons (modelRationalNameCarrier B) (.cons (addName B) (.cons (mulName B) .nil)))))))
      positiveProductBitWithZero DVec.nil = positiveProductBit C D z q := by
  simp only [positiveProductBitWithZero,exRat_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,DVec.nth,rationalProductCodeFormula_tags,rationalLTCodeFormula_tags]
  have h (a b : ℚ) :
      (⨆ s : ℚ, (rationalTag a ∈ᴮ C) ⊓ ((rationalTag b ∈ᴮ D) ⊓
        (truth (z < a) ⊓ (truth (z < b) ⊓ (truth (a*b = s) ⊓ truth (q < s)))))) =
      (rationalTag a ∈ᴮ C) ⊓ ((rationalTag b ∈ᴮ D) ⊓ truth (z < a ∧ z < b ∧ q < a*b)) := by
    rw [← inf_iSup_eq',← inf_iSup_eq',← inf_iSup_eq',← inf_iSup_eq',productCutWitness,
      truth_inf,truth_inf]
  calc
    _ = (⨆ a : ℚ, ⨆ b : ℚ, (rationalTag a ∈ᴮ C) ⊓
        ((rationalTag b ∈ᴮ D) ⊓ truth (z < a ∧ z < b ∧ q < a*b))) :=
      iSup_congr fun a => iSup_congr fun b => h a b
    _ = _ := by
      unfold positiveProductBit
      apply le_antisymm
      · apply iSup_le
        intro a
        apply iSup_le
        intro b
        by_cases hq : z < a ∧ z < b ∧ q < a*b
        · rw [truth,if_pos hq,inf_top_eq]
          exact le_iSup_of_le ⟨(a,b),hq⟩ le_rfl
        · rw [truth,if_neg hq,inf_bot_eq,inf_bot_eq]
          exact bot_le
      · apply iSup_le
        rintro ⟨⟨a,b⟩,hq⟩
        apply le_iSup_of_le a
        apply le_iSup_of_le b
        rw [truth,if_pos hq,inf_top_eq]

private def productLowerBitFormula : F 6 :=
  let zeroTag : F 7 := PaperFormula.instantiate castNatFormula
    (.cons ∅' (.cons (v 0) (.cons (v 5) (.cons (v 6) .nil))))
  let negative : F 7 := PaperFormula.instantiate rationalLTCodeFormula
    (.cons (v 1) (.cons (v 0) (.cons (v 5) (.cons (v 6) .nil))))
  let positive : F 7 := PaperFormula.instantiate positiveProductBitWithZero
    (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 0) (.cons (v 4) (.cons (v 5) (.cons (v 6) .nil)))))))
  exRat (v 3) (bd_and zeroTag (bd_or negative positive))

private theorem productLowerBitFormula_realize (q : ℚ) (C D : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameTag q) (.cons C (.cons D (.cons (modelRationalNameCarrier B)
        (.cons (addName B) (.cons (mulName B) .nil))))))
      productLowerBitFormula DVec.nil = (rationalTag q ∈ᴮ A4CH.nonnegativeMulCut C D) := by
  simp only [productLowerBitFormula,exRat_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_or,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,DVec.nth,boolean_realize_bounded_term_emptyset',natZero_eq_empty,
    castNatFormula_tags,rationalLTCodeFormula_tags,positiveProductBitWithZero_realize]
  have hZero : (⨆ z : ℚ, (truth (z = ((0 : ℕ) : ℚ)) : B) ⊓ (truth (q < z) ⊔ positiveProductBit C D z q)) =
      truth (q < 0) ⊔ positiveProductBit C D 0 q := by
    apply le_antisymm
    · apply iSup_le
      intro z
      by_cases hz : z = 0
      · subst z
        exact inf_le_right
      · rw [truth,if_neg (by exact hz),bot_inf_eq]
        exact bot_le
    · apply le_iSup_of_le (0 : ℚ)
      have hz : (truth ((0 : ℚ) = ((0 : ℕ) : ℚ)) : B) = ⊤ := by simp [truth]
      rw [hz,top_inf_eq]
  rw [hZero,A4CH.nonnegativeMulCut_mem]
  by_cases hq : q < 0
  · simp only [truth,if_pos hq,top_sup_eq]
  · simp only [truth,if_neg hq,bot_sup_eq,positiveProductBit]

private def productMemberFormula : F 6 :=
  let lower : F 7 := PaperFormula.instantiate productLowerBitFormula
    (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 6) .nil))))))
  exRat (v 3) (bd_and (bd_equal (v 1) (v 0)) lower)

private theorem productMemberFormula_realize (z C D : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons C (.cons D (.cons (modelRationalNameCarrier B)
        (.cons (addName B) (.cons (mulName B) .nil))))))
      productMemberFormula DVec.nil = (z ∈ᴮ A4CH.nonnegativeMulCut C D) := by
  simp only [productMemberFormula,exRat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_eq,productLowerBitFormula_realize]
  conv_rhs => rw [bSet.mem_unfold]
  let w (q : ℚ) := if q < 0 then (⊤ : B) else positiveProductBit C D 0 q
  change (⨆ q : ℚ, (z =ᴮ rationalTag q) ⊓ (rationalTag q ∈ᴮ A4CH.nonnegativeMulCut C D)) =
    ⨆ q : ℚ, w q ⊓ (z =ᴮ rationalTag q)
  exact iSup_congr fun q => by rw [A4CH.nonnegativeMulCut_mem,inf_comm]; rfl

private def productWithRationalsFormula : F 6 :=
  bd_all (bd_biimp (mem' (v 0) (v 6))
    (PaperFormula.instantiate productMemberFormula
      (.cons (v 0) (.cons (v 4) (.cons (v 5) (.cons (v 1) (.cons (v 3) (.cons (v 2) .nil))))))))

private theorem productWithRationalsFormula_realize (C D E : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (modelRationalNameCarrier B) (.cons (mulName B) (.cons (addName B)
        (.cons C (.cons D (.cons E .nil))))))
      productWithRationalsFormula DVec.nil = (E =ᴮ A4CH.nonnegativeMulCut C D) := by
  simp only [productWithRationalsFormula,bd_biimp,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,productMemberFormula_realize]
  exact forall_iff_mem_eq _ _

private def productWithArithmeticFormula : F 5 :=
  bd_ex (bd_and
    (PaperFormula.instantiate rationalCarrierFormula (.cons (v 0) (.cons (v 2) (.cons (v 1) .nil))))
    productWithRationalsFormula)

/-- Nonnegative Dedekind product with all scalar arithmetic bound.
The free variables are the two factors and the output name. -/
def nonnegativeDedekindProductFormula : F 3 := bindNaturalSemiring productWithArithmeticFormula

theorem nonnegativeDedekindProductFormula_realize (C D E : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons C (.cons D (.cons E .nil)))
      nonnegativeDedekindProductFormula DVec.nil = (E =ᴮ A4CH.nonnegativeMulCut C D) := by
  change boolean_realize_bounded_formula (S := V B) (.cons C (.cons D (.cons E .nil)))
    (bindNaturalSemiring productWithArithmeticFormula) DVec.nil = _
  rw [bindNaturalSemiring_realize]
  let data := DVec.cons (mulName B) (.cons (addName B) (.cons C (.cons D (.cons E .nil))))
  have he := B_ext_left_realize_bounded_formula productWithRationalsFormula data
  simp only [productWithArithmeticFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,rationalCarrierFormula_realize,V_exists]
  rw [← productWithRationalsFormula_realize]
  exact le_antisymm (iSup_le fun Q => he Q (modelRationalNameCarrier B))
    (le_iSup_of_le (modelRationalNameCarrier B) (le_inf (le_top.trans bSet.bv_refl) le_rfl))

#print axioms nonnegativeDedekindProductFormula_realize

end A4NaturalFormula
