import A4RiskStageValidation
import A4CHFixedMarginalNormalization
import A4CHNamedIidStageGeometryFormula

/-! Build the single and repeated stage validators on the actual rows
queried by the asymptotic comparison. The probability and arithmetic
subformulas use the same row stageTerms. -/

open Fol Lattice A4RiskSeries
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private fromFin fromFin_nth map_fromFin append_first append_last someFields realize_someFields termTuple
  namedTuple realizeTerm realize_termTuple
  from A4RiskSeriesFormula
open private stageRowValue from A4RiskStageValidation

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def stageTerms {n : ℕ} (offset count : ℕ) (h : offset + count ≤ n) : DVec (T n) count :=
  fromFin (fun i => v ⟨offset + i.val, by omega⟩)

private def checkSampleCount : F 45 :=
  mem' (pair' (v 24) (v 0)) (v 35)

private def singleGeometry : F 45 :=
  PaperFormula.instantiate iidSingleStageGeometryFormula
    ((stageTerms 1 7 (by decide)).append (.cons (v 0) (.cons (v 26) (.cons (v 30) (.cons (v 34) .nil)))))

private def singleAtCount (probability : F 45) (arithmetic : F 23) : F 45 :=
  bd_and (bd_and checkSampleCount singleGeometry)
    (bd_and probability (PaperFormula.instantiate arithmetic (stageTerms 1 23 (by decide))))

/-- The single-row probability clause sees the sample count followed by
the row fields, stage index, table and shared experiment parameters. -/
def singleStageRowFormula (probability : F 45) (arithmetic : F 23) : F 44 :=
  bd_ex (bd_and (mem' (v 0) ω') (singleAtCount probability arithmetic))

private def checkRepeatCount : F 45 :=
  mem' (pair' (v 24) (v 0)) (v 36)

private def selectBaseStage : F 68 :=
  mem' (pair' (v 47) (termTuple (stageTerms 0 23 (by decide)))) (v 66)

private def productGeometry : F 68 :=
  PaperFormula.instantiate iidSplitStageGeometryFormula
    ((stageTerms 24 7 (by decide)).append
      ((stageTerms 0 7 (by decide)).concat (v 23)))

private def splitAtCount (probability : F 68) (arithmetic : F 23) : F 45 :=
  bd_and checkRepeatCount
    (someFields 23 (bd_and (bd_and selectBaseStage productGeometry)
      (bd_and probability (PaperFormula.instantiate arithmetic (stageTerms 24 23 (by decide))))))

/-- The repeated-row probability clause sees the matching single row,
repeat count, repeated row, stage index, table and experiment parameters. -/
def splitStageRowFormula (probability : F 68) (arithmetic : F 23) : F 44 :=
  bd_ex (bd_and (mem' (v 0) ω') (splitAtCount probability arithmetic))

/-- The shared base arithmetic and both validators for the queried
stage tables. -/
def iidStageLegalityFormula (singleProbability : F 45) (splitProbability : F 68)
    (arithmetic : F 23) : F 19 :=
  let singleArgs := (DVec.cons (v (n := 19) 17) (stageTerms 0 19 (by decide)))
  let splitArgs := (DVec.cons (v (n := 19) 18) (stageTerms 0 19 (by decide)))
  bd_and (bd_and experimentBaseArithmeticFormula
    (PaperFormula.instantiate (stageTableSoundFormula (singleStageRowFormula singleProbability arithmetic)) singleArgs))
    (PaperFormula.instantiate (stageTableSoundFormula (splitStageRowFormula splitProbability arithmetic)) splitArgs)

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem parts_variables {m : ℕ} (env : DVec (bSet B) m) (offset count : ℕ) (h : offset+count ≤ m) :
    (stageTerms offset count h).map (realizeTerm env) =
      fromFin (fun i => env.nth' ⟨offset+i.val, by omega⟩) :=
  map_fromFin _ _

theorem iidStageLegalityFormula_realize (singleProbability : F 45) (splitProbability : F 68)
    (arithmetic : F 23) (data : DVec (bSet B) 19) :
    boolean_realize_bounded_formula (S := V B) data
      (iidStageLegalityFormula singleProbability splitProbability arithmetic) .nil =
    (boolean_realize_bounded_formula (S := V B) data experimentBaseArithmeticFormula .nil ⊓
      boolean_realize_bounded_formula (S := V B) (.cons (data.nth' 17) data)
        (stageTableSoundFormula (singleStageRowFormula singleProbability arithmetic)) .nil) ⊓
      boolean_realize_bounded_formula (S := V B) (.cons (data.nth' 18) data)
        (stageTableSoundFormula (splitStageRowFormula splitProbability arithmetic)) .nil := by
  have he : (stageTerms 0 19 (by decide)).map (realizeTerm data) = data :=
    (parts_variables data 0 19 (by decide)).trans (fromFin_nth data)
  simp only [iidStageLegalityFormula,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and]
  let rest := (stageTerms 0 19 (by decide)).map (realizeTerm data)
  change (boolean_realize_bounded_formula (S := V B) data experimentBaseArithmeticFormula .nil ⊓
    boolean_realize_bounded_formula (S := V B) (.cons (data.nth' 17) rest)
      (stageTableSoundFormula (singleStageRowFormula singleProbability arithmetic)) .nil) ⊓
    boolean_realize_bounded_formula (S := V B) (.cons (data.nth' 18) rest)
      (stageTableSoundFormula (splitStageRowFormula splitProbability arithmetic)) .nil = _
  rw [show rest = data from he]

#print axioms iidStageLegalityFormula_realize
end A4CH
