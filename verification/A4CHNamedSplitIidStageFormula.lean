import A4CHNamedIidNestedFormula
import A4CHNamedIidSplitCylinders

/-! First-order identification of the actual split multi-task IID
experiment used by the stage comparison. -/

open Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

/-- Arguments are the joint input, training input, test input, number
of tasks, number of samples per task, and one-example carrier. -/
def splitIidStageInputFormula : F 6 :=
  bd_and (mem' (v 4) ω') (bd_ex
    (bd_and (PaperFormula.instantiate finiteRecordSpaceFormula
      (.cons (v 0) (.cons (v 5) (.cons (v 6) .nil))))
      (bd_and (PaperFormula.instantiate iidNestedCarrierFormula
        (.cons (v 2) (.cons (v 4) (.cons (v 0) .nil))))
        (bd_and (PaperFormula.instantiate iidNestedCarrierFormula
          (.cons (v 3) (.cons (v 4) (.cons (v 6) .nil))))
          (PaperFormula.instantiate productSpaceFormula (.cons (v 1) (.cons (v 2) (.cons (v 3) .nil))))))))

private theorem namedIidCarrier_congr {Γ : B} (r : ℕ) {U W : bSet B} (h : Γ ≤ U =ᴮ W) :
    Γ ≤ namedIidCarrier r U =ᴮ namedIidCarrier r W := by
  induction r with
  | zero => exact bSet.bv_refl
  | succ r ih => exact bSet.prod_congr h ih

/-- Exact equality on all proposed names simultaneously. No carriers
are required to have been chosen or checked before evaluating the formula. -/
theorem splitIidStageInputFormula_realize_checked (Z S U X : bSet B) (r n : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons Z (.cons S (.cons U (.cons (bSet.of_nat r) (.cons (bSet.of_nat n) (.cons X .nil))))))
      splitIidStageInputFormula .nil =
      (S =ᴮ namedIidCarrier r (namedIidTrainingTuple X n)) ⊓
        ((U =ᴮ namedIidCarrier r X) ⊓ (Z =ᴮ namedSplitCarrier r (namedIidTrainingTuple X n) X)) := by
  simp only [splitIidStageInputFormula,PaperFormula.realize_instantiate,DVec.map,
    finiteRecordSpaceFormula_realize_checked,iidNestedCarrierFormula_realize_checked,productSpaceFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,V_exists,
    top_le_iff.mp (bSet.of_nat_mem_omega (Γ := (⊤ : B))),top_inf_eq]
  let A := namedIidTrainingTuple X n
  let W := namedIidCarrier r A
  let V := namedIidCarrier r X
  apply le_antisymm
  · apply iSup_le
    intro C
    let Δ := (C =ᴮ A) ⊓ ((S =ᴮ namedIidCarrier r C) ⊓ ((U =ᴮ V) ⊓ (Z =ᴮ bSet.prod S U)))
    have heS : Δ ≤ S =ᴮ W := bSet.bv_trans (inf_le_right.trans inf_le_left)
      (namedIidCarrier_congr r inf_le_left)
    have heU : Δ ≤ U =ᴮ V := inf_le_right.trans (inf_le_right.trans inf_le_left)
    exact le_inf heS (le_inf heU (bSet.bv_trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
      (bSet.prod_congr heS heU)))
  · apply le_iSup_of_le A
    exact le_inf bSet.bv_refl (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.bv_trans (inf_le_right.trans inf_le_right)
        (bSet.prod_congr (bSet.bv_symm inf_le_left) (bSet.bv_symm (inf_le_right.trans inf_le_left))))))

#print axioms splitIidStageInputFormula_realize_checked

end A4CH

