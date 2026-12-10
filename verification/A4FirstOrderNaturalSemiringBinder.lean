import A4FirstOrderNaturalMultiplication

/-! The internal arithmetic graph witnesses can be bound away in any
first-order formula expecting multiplication and addition first. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Binds multiplication and addition by their exact first-order
graph specifications. The first two free variables of the body are
multiplication and addition in that order. -/
def bindNaturalSemiring {n : ℕ} (body : bounded_formula L_ZFC (n+2)) : bounded_formula L_ZFC n :=
  bd_ex (bd_ex (bd_and
    (PaperFormula.instantiate natSemiringGraphsFormula
      (DVec.cons (bd_var 0) (DVec.cons (bd_var 1) DVec.nil))) body))

/-- No Boolean information is lost by binding the arithmetic graphs.
The only possible interpretation is their canonical arithmetic. -/
theorem bindNaturalSemiring_realize {n : ℕ} (body : bounded_formula L_ZFC (n+2)) (args : DVec (bSet B) n) :
    boolean_realize_bounded_formula (S := V B) args (bindNaturalSemiring body) DVec.nil =
      boolean_realize_bounded_formula (S := V B)
        (DVec.cons (modelNaturalOperation B (· * ·)) (DVec.cons (modelNaturalOperation B (· + ·)) args))
        body DVec.nil := by
  simp only [bindNaturalSemiring,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,V_exists,
    natSemiringGraphsFormula_realize]
  apply le_antisymm
  · apply iSup_le
    intro A
    apply iSup_le
    intro M
    let Ac := modelNaturalOperation B (· + ·)
    let Mc := modelNaturalOperation B (· * ·)
    let data := DVec.cons M (DVec.cons A args)
    let canon := DVec.cons Mc (DVec.cons Ac args)
    have hCongr := boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) data canon body DVec.nil
    refine (inf_le_inf_right _ ?_).trans hCongr
    apply le_iInf
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · change (A =ᴮ Ac) ⊓ (M =ᴮ Mc) ≤ M =ᴮ Mc
      exact inf_le_right
    · change (A =ᴮ Ac) ⊓ (M =ᴮ Mc) ≤ A =ᴮ Ac
      exact inf_le_left
    · change (A =ᴮ Ac) ⊓ (M =ᴮ Mc) ≤ args.nth k.val k.isLt =ᴮ args.nth k.val k.isLt
      exact le_top.trans bSet.bv_refl
  · apply le_iSup_of_le (modelNaturalOperation B (· + ·))
    apply le_iSup_of_le (modelNaturalOperation B (· * ·))
    exact le_inf (le_inf (le_top.trans bSet.bv_refl) (le_top.trans bSet.bv_refl)) le_rfl

#print axioms bindNaturalSemiring_realize

end A4NaturalFormula
