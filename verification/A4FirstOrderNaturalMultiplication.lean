import A4FirstOrderNaturalAddition
import Batteries.Tactic.OpenPrivate

/-! The recursive first-order multiplication graph over the first-order
addition graph. Both graphs are pinned to their checked natural values. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private allNat allNat_realize row successor natRow operationSupport
  operationShapeFormula operationShapeFormula_realize modelNaturalOperation_row
  modelNaturalOperation_shape naturalOperation_eq_of_rows from A4FirstOrderNaturalAddition

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def mulShapeFormula : F 2 :=
  PaperFormula.instantiate operationShapeFormula (DVec.cons (v 0) DVec.nil)

private def mulBaseFormula : F 2 :=
  allNat (row (v 1) (v 0) ∅' ∅')

private def mulStepFormula : F 2 :=
  allNat (allNat (allNat (allNat (allNat
    (bd_imp (bd_and (row (v 5) (v 4) (v 3) (v 2))
      (bd_and (successor (v 3) (v 1)) (row (v 6) (v 2) (v 4) (v 0))))
      (row (v 5) (v 4) (v 1) (v 0)))))))

/-- Multiplication graph, given the addition graph as the second argument. -/
def natMulGraphFormula : F 2 :=
  bd_and mulShapeFormula (bd_and mulBaseFormula mulStepFormula)

private def mulBase (G : bSet B) : B := ⨅ a : ℕ, natRow a 0 0 ∈ᴮ G

private def mulStep (G A : bSet B) : B :=
  ⨅ a : ℕ, ⨅ b : ℕ, ⨅ c : ℕ, ⨅ k : ℕ, ⨅ w : ℕ,
    ((natRow a b c ∈ᴮ G) ⊓ (((bSet.of_nat k : bSet B) =ᴮ bSet.of_nat (b+1)) ⊓ (natRow c a w ∈ᴮ A))) ⟹
      (natRow a k w ∈ᴮ G)

private theorem natMulGraphFormula_value (G A : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G (DVec.cons A DVec.nil)) natMulGraphFormula DVec.nil =
      (bSet.is_func G ⊓ operationSupport G) ⊓ (mulBase G ⊓ mulStep G A) := by
  have h0 : (bSet.empty : bSet B) = bSet.of_nat 0 := bSet.check_empty_eq_empty.symm
  have hs (m : ℕ) : bSet.succ (bSet.of_nat m : bSet B) = bSet.of_nat (m+1) :=
    bSet.check_succ_eq_succ_check.symm
  simp only [natMulGraphFormula,mulShapeFormula,operationShapeFormula_realize,mulBaseFormula,
    mulStepFormula,mulBase,mulStep,allNat_realize,row,successor,PaperFormula.realize_instantiate,DVec.map,
    natSuccFormula_realize,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',boolean_realize_bounded_term_emptyset',
    boolean_realize_bounded_term,DVec.nth,h0,hs]

private theorem canonical_mul_realizes :
    (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B)
      (DVec.cons (modelNaturalOperation B (· * ·)) (DVec.cons (modelNaturalOperation B (· + ·)) DVec.nil))
      natMulGraphFormula DVec.nil := by
  rw [natMulGraphFormula_value]
  refine le_inf (modelNaturalOperation_shape _) (le_inf ?_ ?_)
  · apply le_iInf
    intro a
    rw [modelNaturalOperation_row,if_pos (Nat.mul_zero a).symm]
  · apply le_iInf
    intro a
    apply le_iInf
    intro b
    apply le_iInf
    intro c
    apply le_iInf
    intro k
    apply le_iInf
    intro w
    rw [← _root_.deduction,top_inf_eq]
    by_cases hk : k = b+1
    · subst k
      by_cases hc : c = a*b
      · subst c
        by_cases hw : w = a*b+a
        · subst w
          have hOut : (⊤ : B) ≤ natRow a (b+1) (a*b+a) ∈ᴮ modelNaturalOperation B (· * ·) := by
            rw [modelNaturalOperation_row,if_pos (Nat.mul_succ a b).symm]
          exact le_top.trans hOut
        · have h := modelNaturalOperation_row (B := B) (· + ·) (a*b) a w
          rw [if_neg hw] at h
          rw [h,inf_bot_eq,inf_bot_eq]
          exact bot_le
      · rw [modelNaturalOperation_row,if_neg hc,bot_inf_eq]
        exact bot_le
    · rw [bSet.of_nat_inj' hk,bot_inf_eq,inf_bot_eq]
      exact bot_le

theorem natMulGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons G (DVec.cons (modelNaturalOperation B (· + ·)) DVec.nil))
      natMulGraphFormula DVec.nil = (G =ᴮ modelNaturalOperation B (· * ·)) := by
  rw [natMulGraphFormula_value]
  apply le_antisymm
  · apply naturalOperation_eq_of_rows G (· * ·) (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
    intro a b
    induction b with
    | zero =>
      simpa only [Nat.mul_zero] using (inf_le_right.trans inf_le_left).trans (iInf_le (fun a => natRow a 0 0 ∈ᴮ G) a)
    | succ b ih =>
      let A := modelNaturalOperation B (· + ·)
      have hStep : (bSet.is_func G ⊓ operationSupport G) ⊓ (mulBase G ⊓ mulStep G A) ≤ mulStep G A :=
        inf_le_right.trans inf_le_right
      have h := hStep.trans ((iInf_le _ a).trans ((iInf_le _ b).trans ((iInf_le _ (a*b)).trans
        ((iInf_le _ (b+1)).trans (iInf_le _ (a*b+a))))))
      have ha : (⊤ : B) ≤ natRow (a*b) a (a*b+a) ∈ᴮ A := by
        rw [modelNaturalOperation_row,if_pos rfl]
      rw [Nat.mul_succ]
      exact (le_inf h (le_inf ih (le_inf (le_top.trans bSet.bv_refl) (le_top.trans ha)))).trans bv_imp_elim
  · let A := modelNaturalOperation B (· + ·)
    let H := modelNaturalOperation B (· * ·)
    let Δ : B := G =ᴮ H
    have hSwitch := B_ext_left_realize_bounded_formula natMulGraphFormula (DVec.cons A DVec.nil) H G
    rw [← natMulGraphFormula_value]
    exact (le_inf (bSet.bv_symm (le_refl Δ)) (le_top.trans canonical_mul_realizes)).trans hSwitch

/-- Addition and multiplication together form a single first-order
specification with no externally supplied arithmetic graph. -/
def natSemiringGraphsFormula : F 2 :=
  bd_and (PaperFormula.instantiate natAddGraphFormula (DVec.cons (v 1) DVec.nil)) natMulGraphFormula

theorem natSemiringGraphsFormula_realize (G A : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G (DVec.cons A DVec.nil))
      natSemiringGraphsFormula DVec.nil =
        (A =ᴮ modelNaturalOperation B (· + ·)) ⊓ (G =ᴮ modelNaturalOperation B (· * ·)) := by
  let H := modelNaturalOperation B (· + ·)
  simp only [natSemiringGraphsFormula,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,natAddGraphFormula_realize]
  have step (U W : bSet B) {Δ : B} (hEq : Δ ≤ U =ᴮ W)
      (hW : Δ ≤ boolean_realize_bounded_formula (S := V B) (DVec.cons G (DVec.cons U DVec.nil))
        natMulGraphFormula DVec.nil) :
      Δ ≤ boolean_realize_bounded_formula (S := V B) (DVec.cons G (DVec.cons W DVec.nil))
        natMulGraphFormula DVec.nil := by
    have hCongr := boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B))
      (DVec.cons G (DVec.cons U DVec.nil)) (DVec.cons G (DVec.cons W DVec.nil))
      natMulGraphFormula DVec.nil
    refine (le_inf ?_ hW).trans hCongr
    apply le_iInf
    intro j
    fin_cases j
    · exact le_top.trans bSet.bv_refl
    · exact hEq
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [← natMulGraphFormula_realize]
    exact step A H inf_le_left inf_le_right
  · apply le_inf inf_le_left
    exact step H A (bSet.bv_symm inf_le_left) (inf_le_right.trans_eq (natMulGraphFormula_realize G).symm)

#print axioms natMulGraphFormula_realize
#print axioms natSemiringGraphsFormula_realize

end A4NaturalFormula
