import A4CHStageLegalityFormula

/-! Read legal stage rows at the checked values of their internal natural
sample and repeat counts. Repeated rows must reference a real single row. -/

open Fol Lattice A4RiskSeries
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private fromFin fromFin_nth realize_someFields termTuple realizeTerm realize_termTuple
  from A4RiskSeriesFormula
open private stageRowValue from A4RiskStageValidation
open private stageTerms checkSampleCount singleGeometry singleAtCount checkRepeatCount
  selectBaseStage productGeometry splitAtCount from A4CHStageLegalityFormula

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def singleRowEnvironment (data : DVec (bSet B) 19) (table n k : bSet B) (xs : DVec (bSet B) 23) :
    DVec (bSet B) 45 :=
  .cons k (xs.append (.cons n (.cons table data)))

def splitRowEnvironment (data : DVec (bSet B) 19) (table n r : bSet B) (xs base : DVec (bSet B) 23) :
    DVec (bSet B) 68 :=
  base.append (singleRowEnvironment data table n r xs)

set_option maxHeartbeats 2200000 in
private theorem singleAtCount_realize (P : F 45) (A : F 23) (data : DVec (bSet B) 19)
    (table n k : bSet B) (xs : DVec (bSet B) 23) :
    boolean_realize_bounded_formula (S := V B) (singleRowEnvironment data table n k xs)
      (singleAtCount P A) .nil =
    ((bSet.pair n k ∈ᴮ data.nth' 9) ⊓
      boolean_realize_bounded_formula (S := V B)
        (iidSingleStageGeometryArguments (decodeStage xs) k (data.nth' 0) (data.nth' 4) (data.nth' 8))
        iidSingleStageGeometryFormula .nil) ⊓
      (boolean_realize_bounded_formula (S := V B) (singleRowEnvironment data table n k xs) P .nil ⊓
        boolean_realize_bounded_formula (S := V B) xs A .nil) := by
  let env := singleRowEnvironment data table n k xs
  let ts : DVec (T 45) 11 := (stageTerms 1 7 (by decide)).append
    (.cons (v 0) (.cons (v 26) (.cons (v 30) (.cons (v 34) .nil))))
  have hGeom : ts.map (realizeTerm env) =
      iidSingleStageGeometryArguments (decodeStage xs) k (data.nth' 0) (data.nth' 4) (data.nth' 8) := by
    dsimp only [env]
    rw [← fromFin_nth xs]
    rfl
  have hA : (stageTerms 1 23 (by decide)).map (realizeTerm env) = xs := by
    dsimp only [env]
    rw [← fromFin_nth xs]
    rfl
  have hLook : (bSet.pair (realizeTerm env (v 24)) (realizeTerm env (v 0)) ∈ᴮ realizeTerm env (v 35)) =
      (bSet.pair n k ∈ᴮ data.nth' 9) := by
    dsimp only [env]
    rw [← fromFin_nth xs]
    rfl
  simp only [singleAtCount,checkSampleCount,singleGeometry,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',PaperFormula.realize_instantiate]
  change ((bSet.pair (realizeTerm env (v 24)) (realizeTerm env (v 0)) ∈ᴮ realizeTerm env (v 35)) ⊓
      boolean_realize_bounded_formula (S := V B) (ts.map (realizeTerm env)) iidSingleStageGeometryFormula .nil) ⊓
    (boolean_realize_bounded_formula (S := V B) env P .nil ⊓
      boolean_realize_bounded_formula (S := V B) ((stageTerms 1 23 (by decide)).map (realizeTerm env)) A .nil) = _
  rw [hGeom,hA,hLook]

theorem singleStageRowFormula_realize (P : F 45) (A : F 23) (data : DVec (bSet B) 19)
    (table n : bSet B) (xs : DVec (bSet B) 23) :
    stageRowValue (singleStageRowFormula P A) data table n xs =
    ⨆ k : ℕ, ((bSet.pair n (bSet.of_nat k) ∈ᴮ data.nth' 9) ⊓
      boolean_realize_bounded_formula (S := V B)
        (iidSingleStageGeometryArguments (decodeStage xs) (bSet.of_nat k)
          (data.nth' 0) (data.nth' 4) (data.nth' 8)) iidSingleStageGeometryFormula .nil) ⊓
      (boolean_realize_bounded_formula (S := V B)
        (singleRowEnvironment data table n (bSet.of_nat k) xs) P .nil ⊓
        boolean_realize_bounded_formula (S := V B) xs A .nil) := by
  have he := B_ext_left_realize_bounded_formula (singleAtCount P A) (xs.append (.cons n (.cons table data)))
  simp only [stageRowValue,singleStageRowFormula,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_omega',V_exists]
  change (⨆ k : bSet B, (k ∈ᴮ bSet.omega) ⊓
      boolean_realize_bounded_formula (S := V B) (.cons k (xs.append (.cons n (.cons table data))))
        (singleAtCount P A) .nil) = _
  rw [omega_indexed_exists _ he]
  exact iSup_congr (fun k => singleAtCount_realize P A data table n (bSet.of_nat k) xs)

set_option maxHeartbeats 2200000 in
private theorem splitAtCount_realize (P : F 68) (A : F 23) (data : DVec (bSet B) 19)
    (table n r : bSet B) (xs : DVec (bSet B) 23) :
    boolean_realize_bounded_formula (S := V B) (singleRowEnvironment data table n r xs)
      (splitAtCount P A) .nil =
    (bSet.pair n r ∈ᴮ data.nth' 10) ⊓
      ⨆ base : DVec (bSet B) 23,
        ((bSet.pair n (packStage base) ∈ᴮ data.nth' 17) ⊓
          boolean_realize_bounded_formula (S := V B)
            (iidSplitStageGeometryArguments (decodeStage xs) (decodeStage base) r)
            iidSplitStageGeometryFormula .nil) ⊓
          (boolean_realize_bounded_formula (S := V B)
            (splitRowEnvironment data table n r xs base) P .nil ⊓
            boolean_realize_bounded_formula (S := V B) xs A .nil) := by
  let bottom := singleRowEnvironment data table n r xs
  have hRepeat : (bSet.pair (realizeTerm bottom (v 24)) (realizeTerm bottom (v 0)) ∈ᴮ realizeTerm bottom (v 36)) =
      (bSet.pair n r ∈ᴮ data.nth' 10) := by
    dsimp only [bottom]
    rw [← fromFin_nth xs]
    rfl
  simp only [splitAtCount,checkRepeatCount,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',realize_someFields]
  change (bSet.pair (realizeTerm bottom (v 24)) (realizeTerm bottom (v 0)) ∈ᴮ realizeTerm bottom (v 36)) ⊓ _ = _
  rw [hRepeat]
  congr 1
  apply iSup_congr
  intro base
  let env := splitRowEnvironment data table n r xs base
  let ts : DVec (T 68) 15 := (stageTerms 24 7 (by decide)).append
    ((stageTerms 0 7 (by decide)).concat (v 23))
  have hGeom : ts.map (realizeTerm env) =
      iidSplitStageGeometryArguments (decodeStage xs) (decodeStage base) r := by
    dsimp only [env]
    rw [← fromFin_nth xs,← fromFin_nth base]
    rfl
  have hA : (stageTerms 24 23 (by decide)).map (realizeTerm env) = xs := by
    dsimp only [env]
    rw [← fromFin_nth xs,← fromFin_nth base]
    rfl
  have hSelect : (bSet.pair (realizeTerm env (v 47))
      (realizeTerm env (termTuple (stageTerms 0 23 (by decide)))) ∈ᴮ realizeTerm env (v 66)) =
      (bSet.pair n (packStage base) ∈ᴮ data.nth' 17) := by
    rw [realize_termTuple]
    dsimp only [env]
    rw [← fromFin_nth xs,← fromFin_nth base]
    rfl
  simp only [selectBaseStage,productGeometry,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',PaperFormula.realize_instantiate]
  change ((bSet.pair (realizeTerm env (v 47)) (realizeTerm env (termTuple (stageTerms 0 23 (by decide)))) ∈ᴮ
      realizeTerm env (v 66)) ⊓
      boolean_realize_bounded_formula (S := V B) (ts.map (realizeTerm env)) iidSplitStageGeometryFormula .nil) ⊓
    (boolean_realize_bounded_formula (S := V B) env P .nil ⊓
      boolean_realize_bounded_formula (S := V B) ((stageTerms 24 23 (by decide)).map (realizeTerm env)) A .nil) = _
  rw [hSelect,hGeom,hA]

theorem splitStageRowFormula_realize (P : F 68) (A : F 23) (data : DVec (bSet B) 19)
    (table n : bSet B) (xs : DVec (bSet B) 23) :
    stageRowValue (splitStageRowFormula P A) data table n xs =
    ⨆ r : ℕ, (bSet.pair n (bSet.of_nat r) ∈ᴮ data.nth' 10) ⊓
      ⨆ base : DVec (bSet B) 23,
        ((bSet.pair n (packStage base) ∈ᴮ data.nth' 17) ⊓
          boolean_realize_bounded_formula (S := V B)
            (iidSplitStageGeometryArguments (decodeStage xs) (decodeStage base) (bSet.of_nat r))
            iidSplitStageGeometryFormula .nil) ⊓
          (boolean_realize_bounded_formula (S := V B)
            (splitRowEnvironment data table n (bSet.of_nat r) xs base) P .nil ⊓
            boolean_realize_bounded_formula (S := V B) xs A .nil) := by
  have he := B_ext_left_realize_bounded_formula (splitAtCount P A) (xs.append (.cons n (.cons table data)))
  simp only [stageRowValue,splitStageRowFormula,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_omega',V_exists]
  change (⨆ r : bSet B, (r ∈ᴮ bSet.omega) ⊓
      boolean_realize_bounded_formula (S := V B) (.cons r (xs.append (.cons n (.cons table data))))
        (splitAtCount P A) .nil) = _
  rw [omega_indexed_exists _ he]
  exact iSup_congr (fun r => splitAtCount_realize P A data table n (bSet.of_nat r) xs)

#print axioms singleStageRowFormula_realize
#print axioms splitStageRowFormula_realize
end A4CH
