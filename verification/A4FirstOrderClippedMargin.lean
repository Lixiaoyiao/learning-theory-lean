import A4FirstOrderRationalProduct

/-! The literal clipped risk-margin test, with the repeat count read
from the internal repeat function and all scalar arithmetic internal. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private exNat exNat_realize successor from A4FirstOrderNaturalAddition
open private truth truth_inf truth_iSup from A4LearningCutFormula
open private addName mulName natZero_eq_empty natEQ_checked truth_compl truth_sup from A4FirstOrderNaturalNumberCodes
open private magnitudeNum rat_encode_eq from A4FirstOrderRationalTags

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def castNatFormula : F 4 :=
  exNat (bd_and (successor ∅' (v 0))
    (PaperFormula.instantiate (rationalTagRepresentation false)
      (DVec.cons (v 2) (DVec.cons (v 1) (DVec.cons (v 0) (DVec.cons (v 3) (DVec.cons (v 4) DVec.nil)))))))

private theorem castNatFormula_checked (n c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat n) (DVec.cons (bSet.of_nat c) (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))
      castNatFormula DVec.nil = truth (c = Encodable.encode (n : ℚ)) := by
  have hOne : bSet.succ (bSet.empty : bSet B) = bSet.of_nat 1 := by
    rw [natZero_eq_empty]
    exact (bSet.check_succ_eq_succ_check (n := 0)).symm
  simp only [castNatFormula,exNat_realize,boolean_realize_bounded_formula_and,successor,
    PaperFormula.realize_instantiate,DVec.map,natSuccFormula_realize,boolean_realize_bounded_term,
    boolean_realize_bounded_term_emptyset',DVec.nth,hOne,natEQ_checked,rationalTagRepresentation_checked,
    truth_inf,truth_iSup,Bool.false_eq_true,false_implies,true_and]
  congr 1
  rw [rat_encode_eq]
  apply propext
  constructor
  · rintro ⟨_,rfl,_,_,h⟩
    exact h
  · intro h
    exact ⟨1,rfl,by decide,Nat.coprime_one_right n,h⟩

private def oneCodeFormula : F 3 :=
  exNat (bd_and (successor ∅' (v 0))
    (PaperFormula.instantiate castNatFormula
      (DVec.cons (v 0) (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 3) DVec.nil))))))

private theorem oneCodeFormula_checked (c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat c) (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))
      oneCodeFormula DVec.nil = truth (c = Encodable.encode (1 : ℚ)) := by
  have hOne : bSet.succ (bSet.empty : bSet B) = bSet.of_nat 1 := by
    rw [natZero_eq_empty]
    exact (bSet.check_succ_eq_succ_check (n := 0)).symm
  simp only [oneCodeFormula,exNat_realize,boolean_realize_bounded_formula_and,successor,PaperFormula.realize_instantiate,
    DVec.map,natSuccFormula_realize,boolean_realize_bounded_term,boolean_realize_bounded_term_emptyset',
    DVec.nth,hOne,natEQ_checked,castNatFormula_checked,truth_inf,truth_iSup]
  congr 1
  exact propext ⟨fun ⟨_,h,hc⟩ => by simpa only [h] using hc,fun h => ⟨1,rfl,h⟩⟩

private def product {n : ℕ} (a b c A M : T n) : F n :=
  PaperFormula.instantiate rationalProductCodeFormula (DVec.cons a (DVec.cons b (DVec.cons c (DVec.cons A (DVec.cons M DVec.nil)))))

private def less {n : ℕ} (a b A M : T n) : F n :=
  PaperFormula.instantiate rationalLTCodeFormula (DVec.cons a (DVec.cons b (DVec.cons A (DVec.cons M DVec.nil))))

private def minCodeFormula : F 5 :=
  bd_or (bd_and (less (v 0) (v 1) (v 3) (v 4)) (bd_equal (v 2) (v 0)))
    (bd_and (bd_not (less (v 0) (v 1) (v 3) (v 4))) (bd_equal (v 2) (v 1)))

private def CodeProduct (a b c : ℕ) : Prop :=
  ∃ p q r : ℚ, a = Encodable.encode p ∧ b = Encodable.encode q ∧ c = Encodable.encode r ∧ p*q = r

private def CodeLT (a b : ℕ) : Prop :=
  ∃ p q : ℚ, a = Encodable.encode p ∧ b = Encodable.encode q ∧ p < q

private def CodeMin (a b c : ℕ) : Prop :=
  (CodeLT a b ∧ c = a) ∨ (¬ CodeLT a b ∧ c = b)

private theorem product_from_inputs (p q : ℚ) (c : ℕ) :
    CodeProduct (Encodable.encode p) (Encodable.encode q) c ↔ c = Encodable.encode (p*q) := by
  constructor
  · rintro ⟨a,b,r,ha,hb,hc,hr⟩
    have ep : p = a := Encodable.encode_injective ha
    have eq : q = b := Encodable.encode_injective hb
    have he : p*q = r := by rw [ep,eq,hr]
    exact hc.trans (congrArg Encodable.encode he.symm)
  · intro h
    exact ⟨p,q,p*q,rfl,rfl,h,rfl⟩

private theorem less_from_inputs (p q : ℚ) :
    CodeLT (Encodable.encode p) (Encodable.encode q) ↔ p < q := by
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    have ep : p = a := Encodable.encode_injective ha
    have eq : q = b := Encodable.encode_injective hb
    simpa only [ep,eq] using hab
  · intro h
    exact ⟨p,q,rfl,rfl,h⟩

private theorem min_from_inputs (p q : ℚ) (c : ℕ) :
    CodeMin (Encodable.encode p) (Encodable.encode q) c ↔ c = Encodable.encode (min p q) := by
  rw [CodeMin,less_from_inputs]
  by_cases h : p < q
  · simp [h,min_eq_left h.le]
  · simp [h,min_eq_right (le_of_not_gt h)]

private theorem minCodeFormula_checked (a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))))
      minCodeFormula DVec.nil = truth (CodeMin a b c) := by
  simp only [minCodeFormula,less,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_or,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_eq,natEQ_checked,
    rationalLTCodeFormula_checked,truth_inf,truth_compl,truth_sup,CodeMin,CodeLT]

/-- Computes the clipped comparison via the exact cast, two products,
minimization, and strict comparison. Inputs are repeat, epsilon, upper,
lower, addition graph and multiplication graph. -/
def clippedMarginCodeFormula : F 6 :=
  exNat (exNat (exNat (exNat (exNat
    (bd_and (PaperFormula.instantiate castNatFormula
      (DVec.cons (v 5) (DVec.cons (v 4) (DVec.cons (v 9) (DVec.cons (v 10) DVec.nil)))))
      (bd_and (product (v 4) (v 8) (v 3) (v 9) (v 10))
        (bd_and (PaperFormula.instantiate oneCodeFormula
          (DVec.cons (v 2) (DVec.cons (v 9) (DVec.cons (v 10) DVec.nil))))
          (bd_and (PaperFormula.instantiate minCodeFormula
            (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 1) (DVec.cons (v 9) (DVec.cons (v 10) DVec.nil))))))
            (bd_and (product (v 6) (v 1) (v 0) (v 9) (v 10))
              (less (v 7) (v 0) (v 9) (v 10)))))))))))

theorem clippedMarginCodeFormula_checked (r : ℕ) (e u l : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat r) (DVec.cons (modelRationalNameTag e) (DVec.cons (modelRationalNameTag u)
        (DVec.cons (modelRationalNameTag l) (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))))
      clippedMarginCodeFormula DVec.nil = truth (u < e * min 1 ((r : ℚ)*l)) := by
  change boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat r) (DVec.cons (bSet.of_nat (Encodable.encode e))
        (DVec.cons (bSet.of_nat (Encodable.encode u)) (DVec.cons (bSet.of_nat (Encodable.encode l))
          (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))))
      clippedMarginCodeFormula DVec.nil = _
  simp only [clippedMarginCodeFormula,exNat_realize,boolean_realize_bounded_formula_and,product,less,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,castNatFormula_checked,
    oneCodeFormula_checked,minCodeFormula_checked,rationalProductCodeFormula_checked,rationalLTCodeFormula_checked,
    truth_inf,truth_iSup]
  congr 1
  change (∃ a b c d f : ℕ, a = Encodable.encode (r : ℚ) ∧ CodeProduct a (Encodable.encode l) b ∧
    c = Encodable.encode (1 : ℚ) ∧ CodeMin c b d ∧ CodeProduct (Encodable.encode e) d f ∧
    CodeLT (Encodable.encode u) f) = _
  apply propext
  constructor
  · rintro ⟨a,b,c,d,f,rfl,hb,rfl,hd,hf,hlt⟩
    obtain rfl := (product_from_inputs (r : ℚ) l b).mp hb
    obtain rfl := (min_from_inputs 1 ((r : ℚ)*l) d).mp hd
    obtain rfl := (product_from_inputs e (min 1 ((r : ℚ)*l)) f).mp hf
    exact (less_from_inputs u (e * min 1 ((r : ℚ)*l))).mp hlt
  · intro h
    exact ⟨_,_,_,_,_,rfl,(product_from_inputs _ _ _).mpr rfl,rfl,(min_from_inputs _ _ _).mpr rfl,
      (product_from_inputs _ _ _).mpr rfl,(less_from_inputs _ _).mpr h⟩

/-- The margin reads the repeat count from the actual internal function.
The arguments are stage, epsilon, upper, lower, repeat graph, addition,
and multiplication. The comparison has no auxiliary margin-table argument. -/
def repeatClippedMarginFormula : F 7 :=
  exNat (bd_and (mem' (pair' (v 1) (v 0)) (v 5))
    (PaperFormula.instantiate clippedMarginCodeFormula
      (DVec.cons (v 0) (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 4)
        (DVec.cons (v 6) (DVec.cons (v 7) DVec.nil))))))))

theorem repeatClippedMarginFormula_checked (R : bSet B) (n : ℕ) (e u l : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat n) (DVec.cons (modelRationalNameTag e) (DVec.cons (modelRationalNameTag u)
        (DVec.cons (modelRationalNameTag l) (DVec.cons R
          (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil)))))))
      repeatClippedMarginFormula DVec.nil = A4LearningCuts.namedRepeatMargin R n e u l := by
  simp only [repeatClippedMarginFormula,exNat_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,boolean_realize_bounded_term_pair',DVec.nth,clippedMarginCodeFormula_checked]
  rfl

#print axioms clippedMarginCodeFormula_checked
#print axioms repeatClippedMarginFormula_checked

end A4NaturalFormula
