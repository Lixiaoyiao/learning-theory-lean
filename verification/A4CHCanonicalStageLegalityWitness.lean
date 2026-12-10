import A4CHLegalStageTransport

/-! Verify the canonical stage tables by validating their supported
rows, including arbitrary Boolean names for the rows being queried. -/

open Fol Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4RiskSeries

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

open private namedTuple_nth_eq append_first append_last from A4RiskSeriesFormula
open private stageRowValue from A4RiskStageValidation

private theorem stageRowArguments_congr {E : B} {p : ℕ}
    (context : DVec (bSet B) p) (table n m : bSet B) (xs ys : DVec (bSet B) 23)
    (hn : E ≤ n =ᴮ m) (hxy : E ≤ packStage xs =ᴮ packStage ys) :
    E ≤ ⨅ j : Fin (p+25), (V B).eq
      ((xs.append (.cons n (.cons table context))).nth' j)
      ((ys.append (.cons m (.cons table context))).nth' j) := by
  let src := DVec.cons n (DVec.cons table context)
  let dst := DVec.cons m (DVec.cons table context)
  apply le_iInf
  intro j
  change E ≤ (xs.append src).nth' j =ᴮ (ys.append dst).nth' j
  by_cases hj : j.val < 23
  · let i : Fin 23 := ⟨j.val,hj⟩
    have hx : (xs.append src).nth' j = xs.nth' i := append_first src xs i
    have hy : (ys.append dst).nth' j = ys.nth' i := append_first dst ys i
    rw [hx,hy]
    exact hxy.trans (namedTuple_nth_eq xs ys i)
  · let i : Fin (p+2) := ⟨j.val-23,by have := j.isLt; omega⟩
    have hix : j = ⟨23+i.val,by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hix,append_last src i xs,append_last dst i ys]
    refine Fin.cases ?_ (fun r => ?_) i
    · exact hn
    · change E ≤ (DVec.cons table context).nth' r =ᴮ (DVec.cons table context).nth' r
      exact bSet.bv_refl

set_option maxHeartbeats 1200000 in
/-- Each represented row of the named table satisfies the validator
whenever its corresponding indexed row does on its support condition. -/
theorem stageTableSoundFormula_of_rows {G : B} {p : ℕ} {I : Type}
    (predicate : bounded_formula L_ZFC (p+25)) (context : DVec (bSet B) p)
    (data : ℕ → I → ModelRiskCutNames B) (weight : ℕ → I → B)
    (hRows : ∀ (n : ℕ) (i : I), G ⊓ weight n i ≤
      boolean_realize_bounded_formula (S := V B)
        ((stageFields (data n i)).append (.cons (bSet.of_nat n) (.cons (stageTable data weight) context)))
        predicate .nil) :
    G ≤ boolean_realize_bounded_formula (S := V B) (.cons (stageTable data weight) context)
      (stageTableSoundFormula predicate) .nil := by
  rw [stageTableSoundFormula_realize]
  apply le_iInf
  intro n
  rw [← _root_.deduction]
  apply le_iInf
  intro xs
  rw [← _root_.deduction]
  have hr : (bSet.pair n (packStage xs) ∈ᴮ stageTable data weight) =
      ⨆ p : ℕ × I, weight p.1 p.2 ⊓
        (bSet.pair n (packStage xs) =ᴮ bSet.pair (bSet.of_nat p.1) (packStage (stageFields (data p.1 p.2)))) :=
    bSet.mem_unfold
  rw [hr,inf_iSup_eq']
  apply iSup_le
  rintro ⟨m,i⟩
  let T := stageTable data weight
  let ys := stageFields (data m i)
  let E := (G ⊓ (n ∈ᴮ bSet.omega)) ⊓ (weight m i ⊓
    (bSet.pair n (packStage xs) =ᴮ bSet.pair (bSet.of_nat m) (packStage ys)))
  have he := bSet.pair_eq_pair_iff.mp (inf_le_right.trans inf_le_right :
    E ≤ bSet.pair n (packStage xs) =ᴮ bSet.pair (bSet.of_nat m) (packStage ys))
  have hW : E ≤ G ⊓ weight m i := le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
  have hp := hW.trans (hRows m i)
  have hArgs := stageRowArguments_congr context T (bSet.of_nat m) n ys xs (bSet.bv_symm he.1) (bSet.bv_symm he.2)
  exact (le_inf hArgs hp).trans (boolean_realize_bounded_formula_congr
    (inferInstance : Nonempty (V B)) (ys.append (.cons (bSet.of_nat m) (.cons T context)))
    (xs.append (.cons n (.cons T context))) predicate .nil)

#print axioms stageTableSoundFormula_of_rows
end A4RiskSeries

namespace A4CH

open A4RiskSeries
open private stageRowValue from A4RiskStageValidation
open private rowMem_singleCanonical from A4CHLegalStageTransport

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private def interp {n : ℕ} (env : DVec (bSet B) n) (f : F n) : B :=
  boolean_realize_bounded_formula (S := V B) env f .nil

set_option maxHeartbeats 1600000 in
/-- The two actual canonical tables satisfy the combined legality
formula when the selected single and split rows satisfy their clauses. -/
theorem canonicalTables_satisfy_iidStageLegality {G : B}
    (P : F 45) (Q : F 68) (A : F 23) (data : DVec (bSet B) 19)
    (single : ℕ → ModelRiskCutNames B) (product : ℕ → ℕ → ModelRiskCutNames B)
    (hSingleTable : data.nth' 17 = namedIidSingleStageTable (data.nth' 9) single)
    (hProductTable : data.nth' 18 = namedIidProductStageTable (data.nth' 9) (data.nth' 10) product)
    (hArith : G ≤ interp data experimentBaseArithmeticFormula)
    (hSingle : ∀ n k : ℕ, G ⊓ namedIidCountBand (data.nth' 9) n k ≤
      singleRowRequirements P A data n k (stageFields (single k)))
    (hProduct : ∀ n k r : ℕ, G ⊓ (namedIidCountBand (data.nth' 9) n k ⊓ namedIidCountBand (data.nth' 10) n r) ≤
      splitRowRequirements Q A data n r (stageFields (product k r)) (stageFields (single k))) :
    G ≤ interp data (iidStageLegalityFormula P Q A) := by
  rw [interp,iidStageLegalityFormula_realize,hSingleTable,hProductTable]
  have hs : G ≤ interp (.cons (namedIidSingleStageTable (data.nth' 9) single) data)
      (stageTableSoundFormula (singleStageRowFormula P A)) := by
    apply stageTableSoundFormula_of_rows _ _ (fun _ => single) (namedIidCountBand (data.nth' 9))
    intro n k
    change _ ≤ stageRowValue (singleStageRowFormula P A) data (namedIidSingleStageTable (data.nth' 9) single)
      (bSet.of_nat n) (stageFields (single k))
    rw [← hSingleTable,singleStageRowFormula_realize]
    apply le_iSup_of_le k
    have h : G ⊓ namedIidCountBand (data.nth' 9) n k ≤
        singleRowRequirements P A data n k (stageFields (single k)) := hSingle n k
    exact le_inf (le_inf inf_le_right (h.trans inf_le_left)) (h.trans inf_le_right)
  have hp : G ≤ interp (.cons (namedIidProductStageTable (data.nth' 9) (data.nth' 10) product) data)
      (stageTableSoundFormula (splitStageRowFormula Q A)) := by
    apply stageTableSoundFormula_of_rows _ _ (fun _ (p : ℕ × ℕ) => product p.1 p.2)
      (fun n p => namedIidCountBand (data.nth' 9) n p.1 ⊓ namedIidCountBand (data.nth' 10) n p.2)
    rintro n ⟨k,r⟩
    change _ ≤ stageRowValue (splitStageRowFormula Q A) data
      (namedIidProductStageTable (data.nth' 9) (data.nth' 10) product) (bSet.of_nat n) (stageFields (product k r))
    rw [← hProductTable,splitStageRowFormula_realize]
    apply le_iSup_of_le r
    refine le_inf (inf_le_right.trans inf_le_right) (le_iSup_of_le (stageFields (single k)) ?_)
    have h : G ⊓ (namedIidCountBand (data.nth' 9) n k ⊓ namedIidCountBand (data.nth' 10) n r) ≤
        splitRowRequirements Q A data n r (stageFields (product k r)) (stageFields (single k)) := hProduct n k r
    have hBase := rowMem_singleCanonical single (inf_le_right.trans inf_le_left :
      (G ⊓ (namedIidCountBand (data.nth' 9) n k ⊓ namedIidCountBand (data.nth' 10) n r)) ≤
        namedIidCountBand (data.nth' 9) n k)
    exact le_inf (le_inf (hBase.trans_eq (congrArg (fun T =>
      bSet.pair (bSet.of_nat n) (packStage (stageFields (single k))) ∈ᴮ T) hSingleTable.symm))
      (h.trans inf_le_left)) (h.trans inf_le_right)
  exact le_inf (le_inf hArith hs) hp

#print axioms canonicalTables_satisfy_iidStageLegality
end A4CH
