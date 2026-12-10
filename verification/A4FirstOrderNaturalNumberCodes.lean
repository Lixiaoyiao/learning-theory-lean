import A4FirstOrderNaturalMultiplication
import A4LearningCutFormula

/-! First-order arithmetic of the natural-number representation
used by Mathlib's checked rational tags. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private allNat exNat allNat_realize exNat_realize row successor natRow
  modelNaturalOperation_row from A4FirstOrderNaturalAddition
open private truth truth_inf truth_imp truth_iSup truth_iInf from A4LearningCutFormula

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private theorem truth_sup (P Q : Prop) :
    ((truth P : B) ⊔ truth Q) = truth (P ∨ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [truth,hp,hq]

private theorem truth_compl (P : Prop) :
    (truth P : B)ᶜ = truth (¬ P) := by
  by_cases h : P <;> simp [truth,h]

private theorem natLT_checked (a b : ℕ) :
    ((bSet.of_nat a : bSet B) ∈ᴮ bSet.of_nat b) = truth (a < b) := by
  by_cases h : a < b
  · rw [truth,if_pos h]
    exact le_antisymm le_top (bSet.of_nat_mem_of_lt' h)
  · rw [truth,if_neg h]
    exact bSet.not_check_mem_iff.mp (fun hx => h (PSet.lt_of_ofNat_mem hx))

private theorem natEQ_checked (a b : ℕ) :
    ((bSet.of_nat a : bSet B) =ᴮ bSet.of_nat b) = truth (a = b) := by
  by_cases h : a = b
  · subst b
    rw [truth,if_pos rfl]
    exact le_antisymm le_top bSet.bv_refl
  · rw [truth,if_neg h,bSet.of_nat_inj' h]

private theorem natZero_eq_empty : (bSet.empty : bSet B) = bSet.of_nat 0 :=
  bSet.check_empty_eq_empty.symm

private theorem naturalOperation_truth (f : ℕ → ℕ → ℕ) (a b c : ℕ) :
    ((natRow a b c : bSet B) ∈ᴮ modelNaturalOperation B f) = truth (c = f a b) := by
  rw [modelNaturalOperation_row]
  by_cases h : c = f a b <;> simp [truth,h]

private abbrev addName (B : Type) [NontrivialCompleteBooleanAlgebra B] :=
  modelNaturalOperation B (· + ·)

private abbrev mulName (B : Type) [NontrivialCompleteBooleanAlgebra B] :=
  modelNaturalOperation B (· * ·)

/-- Natural pairing uses the same squared-shell order as Mathlib.
The free arguments are the two inputs, their code, addition, and multiplication. -/
def natPairCodeFormula : F 5 :=
  bd_or
    (bd_and (mem' (v 0) (v 1))
      (exNat (bd_and (row (v 5) (v 2) (v 2) (v 0)) (row (v 4) (v 0) (v 1) (v 3)))))
    (bd_and (bd_not (mem' (v 0) (v 1)))
      (exNat (exNat (bd_and (row (v 6) (v 2) (v 2) (v 1))
        (bd_and (row (v 5) (v 1) (v 2) (v 0)) (row (v 5) (v 0) (v 3) (v 4)))))))

theorem natPairCodeFormula_checked (a b c : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (bSet.of_nat c)
        (DVec.cons (addName B) (DVec.cons (mulName B) DVec.nil))))) natPairCodeFormula DVec.nil =
      if c = Nat.pair a b then ⊤ else ⊥ := by
  simp only [natPairCodeFormula,exNat_realize,row,boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_not,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,natLT_checked]
  change ((truth (a<b) : B) ⊓ (⨆ d : ℕ,
      (natRow b b d ∈ᴮ mulName B) ⊓ (natRow d a c ∈ᴮ addName B))) ⊔
      ((truth (a<b) : B)ᶜ ⊓ (⨆ d : ℕ, ⨆ e : ℕ,
        (natRow a a d ∈ᴮ mulName B) ⊓ ((natRow d a e ∈ᴮ addName B) ⊓
          (natRow e b c ∈ᴮ addName B)))) = _
  have hTruth : (if c = Nat.pair a b then (⊤ : B) else ⊥) = truth (c = Nat.pair a b) := by
    by_cases h : c = Nat.pair a b <;> simp [truth,h]
  rw [hTruth]
  simp only [naturalOperation_truth,truth_inf,truth_sup,truth_compl,truth_iSup]
  congr 1
  apply propext
  by_cases h : a < b
  · simp only [h,true_and,false_and,or_false,not_true_eq_false,Nat.pair,if_true]
    constructor
    · rintro ⟨d,hd,hc⟩
      simpa [hd] using hc
    · intro hc
      exact ⟨b*b,rfl,hc⟩
  · simp only [h,false_and,false_or,not_false_eq_true,true_and,Nat.pair,if_false]
    constructor
    · rintro ⟨d,e,hd,he,hc⟩
      simpa [he,hd] using hc
    · intro hc
      exact ⟨a*a,a*a+a,rfl,rfl,hc⟩

private def divides {n : ℕ} (d t M : T n) : F n :=
  exNat (row (lift_bounded_term1 M) (lift_bounded_term1 d) (v 0) (lift_bounded_term1 t))

private def coprimeFormula : F 3 :=
  allNat (bd_imp (bd_and (divides (v 0) (v 1) (v 3)) (divides (v 0) (v 2) (v 3)))
    (successor ∅' (v 0)))

private theorem divides_checked (d t : ℕ) :
    (⨆ q : ℕ, ((natRow d q t : bSet B) ∈ᴮ mulName B)) = truth (d ∣ t) := by
  simp only [naturalOperation_truth,truth_iSup]
  rfl

theorem natCoprimeFormula_checked (a b : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) (DVec.cons (mulName B) DVec.nil)))
      coprimeFormula DVec.nil = if Nat.Coprime a b then ⊤ else ⊥ := by
  simp only [coprimeFormula,allNat_realize,divides,exNat_realize,successor,
    PaperFormula.realize_instantiate,DVec.map,natSuccFormula_realize,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_and,row,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_emptyset',boolean_realize_bounded_term_subst_lift,boolean_realize_bounded_term,DVec.nth]
  have hOne : bSet.succ (bSet.empty : bSet B) = bSet.of_nat 1 := by
    rw [natZero_eq_empty]
    exact (bSet.check_succ_eq_succ_check (n := 0)).symm
  have hTruth : (if Nat.Coprime a b then (⊤ : B) else ⊥) = truth (Nat.Coprime a b) := by
    by_cases h : Nat.Coprime a b <;> simp [truth,h]
  rw [hTruth]
  simp only [hOne,divides_checked,natEQ_checked,truth_inf,truth_imp,truth_iInf]
  congr 1
  apply propext
  constructor
  · intro H
    exact Nat.coprime_iff_gcd_eq_one.mpr (H (Nat.gcd a b) ⟨Nat.gcd_dvd_left a b,Nat.gcd_dvd_right a b⟩)
  · intro H d hd
    exact Nat.dvd_one.mp (Nat.coprime_iff_gcd_eq_one.mp H ▸ Nat.dvd_gcd hd.1 hd.2)

#print axioms natPairCodeFormula_checked
#print axioms natCoprimeFormula_checked

end A4NaturalFormula
