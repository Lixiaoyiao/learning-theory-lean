import A4CHStageLegalitySemantics
import A4CHNamedStageProbabilityBands
import A4FirstOrderProbabilityProductGraph

/-! Stage probability clauses with canonical arithmetic bound internally,
using the exact measure and completion validators. -/

open Fol Lattice A4RiskSeries A4SectionRisk A4NaturalFormula A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private fromFin_nth append_first append_last someFields realize_someFields from A4RiskSeriesFormula

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def canonicalProbabilityArithmetic : F 5 :=
  let atReal := PaperFormula.instantiate boundRoundedCutCarrierFormula (.cons (v (n := 5) 0) .nil)
  let atZero := PaperFormula.instantiate realZeroFormula (.cons (v (n := 5) 1) .nil)
  let atOne := PaperFormula.instantiate realOneFormula (.cons (v (n := 5) 2) .nil)
  let atAdd := PaperFormula.instantiate probabilityCutAdditionGraphFormula (.cons (v (n := 5) 3) .nil)
  let atMul := PaperFormula.instantiate probabilityCutProductGraphFormula (.cons (v (n := 5) 4) .nil)
  bd_and (bd_and (bd_and (bd_and atReal atZero) atOne) atAdd) atMul

private def bindsProbabilityArithmetic {n : ℕ} (f : F (n+5)) : F n :=
  someFields 5 (bd_and (canonicalProbabilityArithmetic.cast (by omega)) f)

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def arithmeticNames (B : Type) [NontrivialCompleteBooleanAlgebra B] : DVec (bSet B) 5 :=
  .cons (roundedCutCarrier B) (.cons (checkedCut 0) (.cons (checkedCut 1)
    (.cons (namedProbabilityCutAdditionGraph B) (.cons (namedProbabilityCutProductGraph B) .nil))))

private theorem bindsProbabilityArithmetic_realize {n : ℕ} (f : F (n+5)) (inputs : DVec (bSet B) n) :
    boolean_realize_bounded_formula (S := V B) inputs (bindsProbabilityArithmetic f) .nil =
    boolean_realize_bounded_formula (S := V B) ((arithmeticNames B).append inputs) f .nil := by
  rw [bindsProbabilityArithmetic,realize_someFields]
  have h (xs : DVec (bSet B) 5) :
      boolean_realize_bounded_formula (S := V B) (xs.append inputs)
        (canonicalProbabilityArithmetic.cast (by omega)) .nil =
      ((((xs.nth' 0 =ᴮ roundedCutCarrier B) ⊓ (xs.nth' 1 =ᴮ checkedCut 0)) ⊓
        (xs.nth' 2 =ᴮ checkedCut 1)) ⊓ (xs.nth' 3 =ᴮ namedProbabilityCutAdditionGraph B)) ⊓
        (xs.nth' 4 =ᴮ namedProbabilityCutProductGraph B) := by
    rw [← fromFin_nth xs]
    simp only [canonicalProbabilityArithmetic,boolean_realize_cast_bounded_formula,
      boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,
      boundRoundedCutCarrierFormula_realize,realZeroFormula_realize,realOneFormula_realize,
      probabilityCutAdditionGraphFormula_realize,probabilityCutProductGraphFormula_realize]
    rfl
  simp only [boolean_realize_bounded_formula_and,h]
  apply le_antisymm
  · apply iSup_le
    intro xs
    let D := ((((xs.nth' 0 =ᴮ roundedCutCarrier B) ⊓ (xs.nth' 1 =ᴮ checkedCut 0)) ⊓
      (xs.nth' 2 =ᴮ checkedCut 1)) ⊓ (xs.nth' 3 =ᴮ namedProbabilityCutAdditionGraph B)) ⊓
      (xs.nth' 4 =ᴮ namedProbabilityCutProductGraph B)
    have hSmall (i : Fin 5) : D ≤ xs.nth' i =ᴮ (arithmeticNames B).nth' i := by
      fin_cases i
      · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
      · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
      · exact inf_le_left.trans (inf_le_left.trans inf_le_right)
      · exact inf_le_left.trans inf_le_right
      · exact inf_le_right
    have hEq : D ≤ ⨅ j : Fin (n+5), (V B).eq ((xs.append inputs).nth' j) (((arithmeticNames B).append inputs).nth' j) := by
      apply le_iInf
      intro j
      by_cases hj : j.val < 5
      · let i : Fin 5 := ⟨j.val,hj⟩
        change D ≤ (xs.append inputs).nth' j =ᴮ ((arithmeticNames B).append inputs).nth' j
        have hx : (xs.append inputs).nth' j = xs.nth' i := append_first inputs xs i
        have hy : ((arithmeticNames B).append inputs).nth' j = (arithmeticNames B).nth' i :=
          append_first inputs (arithmeticNames B) i
        rw [hx,hy]
        exact hSmall i
      · let i : Fin n := ⟨j.val - 5, by omega⟩
        have he : j = ⟨5+i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        change D ≤ (xs.append inputs).nth' j =ᴮ ((arithmeticNames B).append inputs).nth' j
        rw [he,append_last,append_last]
        exact bSet.bv_refl
    exact (inf_le_inf_right _ hEq).trans (boolean_realize_bounded_formula_congr
      (inferInstance : Nonempty (V B)) _ _ f .nil)
  · apply le_iSup_of_le (arithmeticNames B)
    exact le_inf (le_inf (le_inf (le_inf (le_inf bSet.bv_refl bSet.bv_refl)
      bSet.bv_refl) bSet.bv_refl) bSet.bv_refl) le_rfl

def singleStageProbabilityClause : F 45 :=
  bindsProbabilityArithmetic (PaperFormula.instantiate namedSingleStageProbabilityFormula
    (.cons (v 13) (.cons (v 14) (.cons (v 15) (.cons (v 16) (.cons (v 20)
      (.cons (v 5) (.cons (v 31) (.cons (v 32) (.cons (v 42)
        (.cons (v 0) (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 4) .nil)))))))))))))))

def splitStageProbabilityClause : F 68 :=
  bindsProbabilityArithmetic (PaperFormula.instantiate namedSplitStageProbabilityFormula
    (.cons (v 36) (.cons (v 37) (.cons (v 38) (.cons (v 39) (.cons (v 43)
      (.cons (v 28) (.cons (v 10) (.cons (v 11) (.cons (v 14) (.cons (v 13)
        (.cons (v 19) (.cons (v 15) (.cons (v 0) (.cons (v 1) (.cons (v 2)
          (.cons (v 3) (.cons (v 4) .nil))))))))))))))))))

set_option maxHeartbeats 1900000 in
theorem singleStageProbabilityClause_realize (d : DVec (bSet B) 19) (table n k : bSet B)
    (xs : DVec (bSet B) 23) :
    boolean_realize_bounded_formula (S := V B) (singleRowEnvironment d table n k xs) singleStageProbabilityClause .nil =
    boolean_realize_bounded_formula (S := V B)
      (namedSingleStageProbabilityArguments (decodeStage xs) k (d.nth' 0) (d.nth' 1) (d.nth' 11))
      namedSingleStageProbabilityFormula .nil := by
  rw [singleStageProbabilityClause,bindsProbabilityArithmetic_realize,PaperFormula.realize_instantiate]
  rw [← fromFin_nth xs]
  rfl

set_option maxHeartbeats 2300000 in
theorem splitStageProbabilityClause_realize (d : DVec (bSet B) 19) (table n r : bSet B)
    (xs ys : DVec (bSet B) 23) :
    boolean_realize_bounded_formula (S := V B) (splitRowEnvironment d table n r xs ys) splitStageProbabilityClause .nil =
    let b := decodeStage ys
    boolean_realize_bounded_formula (S := V B) (namedSplitStageProbabilityArguments (decodeStage xs) r
      b.training b.testing b.trainComplete b.testComplete b.trainMeasure b.testMeasure) namedSplitStageProbabilityFormula .nil := by
  rw [splitStageProbabilityClause,bindsProbabilityArithmetic_realize,PaperFormula.realize_instantiate]
  rw [← fromFin_nth xs,← fromFin_nth ys]
  rfl

#print axioms singleStageProbabilityClause_realize
#print axioms splitStageProbabilityClause_realize
end A4CH
