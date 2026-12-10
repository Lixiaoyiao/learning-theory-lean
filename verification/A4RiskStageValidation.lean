import A4StagedLearningArithmeticModels

/-! Read the actual rows of a stage table with an internal first-order
predicate and transfer risk bounds through equality of the row fields. -/

open Fol Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4RiskSeries

open private fromFin map_fromFin fromFin_nth append_first append_last
  someFields realize_someFields namedTuple termTuple realizeTerm realize_termTuple
  fields fieldRisk fieldRisk_fields fieldRisk_congr from A4RiskSeriesFormula

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev stageFields (d : ModelRiskCutNames B) : DVec (bSet B) 23 := fields d
abbrev packStage (xs : DVec (bSet B) 23) : bSet B := namedTuple xs

/-- The first twenty-three fields of a row in the risk formula's order. -/
def decodeStage (x : DVec (bSet B) 23) : ModelRiskCutNames B :=
  ⟨x.nth' 0,x.nth' 1,x.nth' 2,x.nth' 3,x.nth' 4,x.nth' 5,x.nth' 6,x.nth' 7,
    x.nth' 8,x.nth' 9,x.nth' 10,x.nth' 11,x.nth' 12,x.nth' 13,x.nth' 14,x.nth' 15,
    x.nth' 16,x.nth' 17,x.nth' 18,x.nth' 19,x.nth' 20,x.nth' 21,x.nth' 22⟩

theorem stageFields_decode (x : DVec (bSet B) 23) : stageFields (decodeStage x) = x := by
  exact (show stageFields (decodeStage x) = fromFin x.nth' from rfl).trans (fromFin_nth x)

private theorem tuple_congr {G : B} :
    ∀ {n} (x y : DVec (bSet B) n),
      (∀ i : Fin n, G ≤ x.nth' i =ᴮ y.nth' i) → G ≤ namedTuple x =ᴮ namedTuple y
  | _, .nil, .nil, _ => bSet.bv_refl
  | _, .cons _ x, .cons _ y, h => bSet.pair_congr (h 0) (tuple_congr x y (fun i => h i.succ))

theorem packStage_congr {G : B} {x y : DVec (bSet B) 23}
    (h : ∀ i : Fin 23, G ≤ x.nth' i =ᴮ y.nth' i) :
    G ≤ packStage x =ᴮ packStage y := tuple_congr x y h

/-- The lookup premise of the row validator. The input consists of
the fields, stage number, table and optional extra context. -/
private def lookupStage {p : ℕ} : F (p+25) :=
  let ts : DVec (T (p+25)) 23 := fromFin fun i => v ⟨i.val, by omega⟩
  mem' (pair' (v 23) (termTuple ts)) (v 24)

private theorem lookupStage_realize {p : ℕ} (data : DVec (bSet B) p)
    (table n : bSet B) (xs : DVec (bSet B) 23) :
    boolean_realize_bounded_formula (S := V B) (xs.append (.cons n (.cons table data))) (lookupStage (p := p)) .nil =
      (bSet.pair n (packStage xs) ∈ᴮ table) := by
  let base := DVec.cons n (DVec.cons table data)
  let env := xs.append base
  let ts : DVec (T (p+25)) 23 := fromFin fun i => v ⟨i.val, by omega⟩
  have hts : ts.map (realizeTerm env) = xs := by
    calc
      _ = fromFin (realizeTerm env ∘ fun (i : Fin 23) => v ⟨i.val, by omega⟩) :=
        map_fromFin _ _
      _ = fromFin xs.nth' := by
        apply congrArg fromFin
        funext i
        change env.nth i.val _ = xs.nth' i
        exact append_first base xs i
      _ = xs := fromFin_nth xs
  have h0 : realizeTerm env (v 23) = n := append_last base 0 xs
  have h1 : realizeTerm env (v 24) = table := append_last base 1 xs
  change (bSet.pair (realizeTerm env (v 23)) (realizeTerm env (termTuple ts)) ∈ᴮ realizeTerm env (v 24)) = _
  rw [realize_termTuple,hts,h0,h1]

/-- A row validator for the actual table used by the risk comparison.
Its predicate sees the twenty-three fields, the stage, the table and the shared context. -/
def stageTableSoundFormula {p : ℕ} (predicate : F (p+25)) : F (p+1) :=
  bd_all (bd_imp (mem' (v 0) ω')
    (bd_not (someFields 23 (bd_and lookupStage (bd_not predicate)))))

private def stageRowValue {p : ℕ} (predicate : F (p+25)) (context : DVec (bSet B) p)
    (table n : bSet B) (xs : DVec (bSet B) 23) : B :=
  boolean_realize_bounded_formula (S := V B) (xs.append (.cons n (.cons table context))) predicate .nil

theorem stageTableSoundFormula_realize {p : ℕ} (predicate : F (p+25))
    (context : DVec (bSet B) p) (table : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons table context) (stageTableSoundFormula predicate) .nil =
      (⨅ n : bSet B, (n ∈ᴮ bSet.omega) ⟹ ⨅ xs : DVec (bSet B) 23,
        (bSet.pair n (packStage xs) ∈ᴮ table) ⟹ stageRowValue predicate context table n xs) := by
  simp only [stageTableSoundFormula,boolean_realize_bounded_formula,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_term_omega',V_forall,
    boolean_realize_bounded_formula_not,realize_someFields,boolean_realize_bounded_formula_and,
    compl_iSup,compl_inf,compl_compl,stageRowValue,imp]
  apply iInf_congr
  intro n
  change (n ∈ᴮ bSet.omega)ᶜ ⊔
    (⨅ xs, (boolean_realize_bounded_formula (S := V B) (xs.append (.cons n (.cons table context)))
      (lookupStage (p := p)) .nil)ᶜ ⊔ stageRowValue predicate context table n xs) = _
  congr 1
  apply iInf_congr
  intro xs
  rw [lookupStage_realize context table n xs]
  rfl

theorem stageRow_of_sound {p : ℕ} (predicate : F (p+25)) (context : DVec (bSet B) p)
    (table : bSet B) {G : B}
    (h : G ≤ boolean_realize_bounded_formula (S := V B) (.cons table context) (stageTableSoundFormula predicate) .nil)
    (n : ℕ) (xs : DVec (bSet B) 23) :
    G ⊓ (bSet.pair (bSet.of_nat n) (packStage xs) ∈ᴮ table) ≤
      stageRowValue predicate context table (bSet.of_nat n) xs := by
  rw [stageTableSoundFormula_realize] at h
  have he := (le_inf (h.trans (iInf_le _ (bSet.of_nat n))) bSet.of_nat_mem_omega).trans bv_imp_elim
  exact _root_.deduction.mpr (he.trans (iInf_le _ xs))

/-- All rows which can contribute to the candidate's risk cut have a
reference row with the same fields on the evaluation condition. -/
theorem stageValue_le_with_row_transport {G : B} (k : Kind) (q n candidate reference : bSet B)
    (h : ∀ x : DVec (bSet B) 23, G ⊓ (bSet.pair n (packStage x) ∈ᴮ candidate) ≤
      ⨆ y : DVec (bSet B) 23, (bSet.pair n (packStage y) ∈ᴮ reference) ⊓ (packStage x =ᴮ packStage y)) :
    G ⊓ stageValue k q n candidate ≤ stageValue k q n reference := by
  unfold stageValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro x
  rw [← inf_assoc]
  refine (inf_le_inf_right _ (h x)).trans ?_
  rw [iSup_inf_eq']
  apply iSup_le
  intro y
  apply le_iSup_of_le y
  exact le_inf (inf_le_left.trans inf_le_left)
    ((inf_le_inf_right _ (inf_le_right : ((bSet.pair n (packStage y) ∈ᴮ reference) ⊓
        (packStage x =ᴮ packStage y)) ≤ packStage x =ᴮ packStage y)).trans (fieldRisk_congr k x y q))

theorem stageRow_mem_fixed (d : ModelRiskCutNames B) (n : ℕ) :
    (⊤ : B) ≤ bSet.pair (bSet.of_nat n) (packStage (stageFields d)) ∈ᴮ fixedRiskStageTable (fun _ => d) := by
  rw [fixedRiskStageTable,bSet.mem_unfold]
  exact le_iSup_of_le (n,PUnit.unit) (le_inf le_rfl bSet.bv_refl)

#print axioms stageTableSoundFormula_realize
#print axioms stageValue_le_with_row_transport
end A4RiskSeries
