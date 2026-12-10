import A4FixedMarginalSentenceAssembly
import A4FirstOrderProbabilityAdditionGraph
import A4FirstOrderRealConstants

/-! The candidate fixed marginal and Borel presentations agree with
their canonical arithmetic and generated algebras on the forcing condition. -/

open Fol Lattice A4NaturalFormula A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private fromFin fromFin_nth from A4RiskSeriesFormula

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- Interpret the four numerical names in the base experiment by the
canonical Dedekind carrier, addition graph, zero and one. -/
def experimentBaseArithmeticFormula : F 19 :=
  bd_and (bd_and
    (PaperFormula.instantiate boundRoundedCutCarrierFormula (.cons (v 13) .nil))
    (PaperFormula.instantiate probabilityCutAdditionGraphFormula (.cons (v 14) .nil)))
    (bd_and
      (PaperFormula.instantiate realZeroFormula (.cons (v 15) .nil))
      (PaperFormula.instantiate realOneFormula (.cons (v 16) .nil)))

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem experimentBaseArithmeticFormula_realize (d : DVec (bSet B) 19) :
    boolean_realize_bounded_formula (S := V B) d experimentBaseArithmeticFormula .nil =
      ((d.nth' 13 =ᴮ roundedCutCarrier B) ⊓ (d.nth' 14 =ᴮ namedProbabilityCutAdditionGraph B)) ⊓
      ((d.nth' 15 =ᴮ checkedCut 0) ⊓ (d.nth' 16 =ᴮ checkedCut 1)) := by
  simp only [experimentBaseArithmeticFormula,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,
    boundRoundedCutCarrierFormula_realize,probabilityCutAdditionGraphFormula_realize,
    realZeroFormula_realize,realOneFormula_realize,DVec.nth']
  rfl

def normalizedMarginalArguments (d : DVec (bSet B) 19) : DVec (bSet B) 17 :=
  fixedMarginalExperimentArguments
    (d.nth' 0) (generatedBorelName (d.nth' 0) (d.nth' 2)) (d.nth' 2) (d.nth' 3)
    (d.nth' 4) (generatedBorelName (d.nth' 4) (d.nth' 6)) (d.nth' 6) (d.nth' 7)
    (d.nth' 8) (d.nth' 9) (d.nth' 10) (d.nth' 11) (d.nth' 12)
    (roundedCutCarrier B) (namedProbabilityCutAdditionGraph B) (checkedCut 0) (checkedCut 1)

private theorem rawBaseFields (d : DVec (bSet B) 19) :
    d.trunc 17 (by decide) =
      fixedMarginalExperimentArguments (d.nth' 0) (d.nth' 1) (d.nth' 2) (d.nth' 3)
        (d.nth' 4) (d.nth' 5) (d.nth' 6) (d.nth' 7) (d.nth' 8) (d.nth' 9)
        (d.nth' 10) (d.nth' 11) (d.nth' 12) (d.nth' 13) (d.nth' 14) (d.nth' 15) (d.nth' 16) := by
  calc
    _ = fromFin (d.trunc 17 (by decide)).nth' := (fromFin_nth _).symm
    _ = fromFin (fun i : Fin 17 => d.nth' ⟨i.val, by omega⟩) := by
      apply congrArg fromFin
      funext i
      exact DVec.trunc_nth
    _ = _ := rfl

set_option maxHeartbeats 1300000 in
theorem normalizedFixedMarginalBase {G : B} (d : DVec (bSet B) 19)
    (hBase : G ≤ fixedMarginalBaseValue d)
    (hA : G ≤ boolean_realize_bounded_formula (S := V B) d experimentBaseArithmeticFormula .nil) :
    (G ≤ boolean_realize_bounded_formula (S := V B) (normalizedMarginalArguments d)
      fixedMarginalExperimentFormula .nil) ∧
    (G ≤ d.nth' 1 =ᴮ generatedBorelName (d.nth' 0) (d.nth' 2)) ∧
    (G ≤ d.nth' 5 =ᴮ generatedBorelName (d.nth' 4) (d.nth' 6)) := by
  have hB := hBase
  change G ≤ boolean_realize_bounded_formula (S := V B) (d.trunc 17 (by decide))
    fixedMarginalExperimentFormula .nil at hB
  rw [show (d.trunc 17 (by decide) : DVec (V B) 17) = _ from rawBaseFields d,fixedMarginalExperimentFormula_realize,
    countableBorelPresentationFormula_realize,countableBorelPresentationFormula_realize] at hB
  have hX := hB.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have hY := hB.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have hXe : G ≤ d.nth' 1 =ᴮ generatedBorelName (d.nth' 0) (d.nth' 2) :=
    hX.trans (inf_le_right.trans inf_le_left)
  have hYe : G ≤ d.nth' 5 =ᴮ generatedBorelName (d.nth' 4) (d.nth' 6) :=
    hY.trans (inf_le_right.trans inf_le_left)
  have ha := hA.trans_eq (experimentBaseArithmeticFormula_realize d)
  let src := d.trunc 17 (by decide)
  let dst := normalizedMarginalArguments d
  have hEq : G ≤ ⨅ i : Fin 17, (V B).eq (src.nth' i) (dst.nth' i) := by
    apply le_iInf
    intro i
    change G ≤ (d.trunc 17 (by decide)).nth' i =ᴮ (normalizedMarginalArguments d).nth' i
    rw [rawBaseFields]
    fin_cases i <;> first
      | exact hXe
      | exact hYe
      | exact ha.trans (inf_le_left.trans inf_le_left)
      | exact ha.trans (inf_le_left.trans inf_le_right)
      | exact ha.trans (inf_le_right.trans inf_le_left)
      | exact ha.trans (inf_le_right.trans inf_le_right)
      | exact bSet.bv_refl
  exact ⟨(le_inf hEq hBase).trans
      (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) src dst fixedMarginalExperimentFormula .nil),
    hXe,hYe⟩

#print axioms normalizedFixedMarginalBase
end A4CH
