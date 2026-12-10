import A4FirstOrderWholeMeshFloor
import A4FirstOrderDedekindScale
import A4BooleanGridAddition

/-! The entire canonical weighted grid-addition table. Its output is
the Dedekind sum of the prior score and the exact rational scaling
of the current cell mass. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private exNat exNat_realize from A4FirstOrderNaturalAddition
open private exRat exRat_realize from A4RiskSeriesRepeatArithmetic
open private addName mulName from A4FirstOrderNaturalNumberCodes
open private truth from A4LearningCutFormula
open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def weightedValueFormula : F 8 :=
  let ratio : F 9 := PaperFormula.instantiate naturalRatioFormula
    (.cons (v 0) (.cons (v 2) (.cons (v 1) (.cons (v 8) (.cons (v 7) .nil)))))
  let scale : F 10 := PaperFormula.instantiate dedekindScaleFormula
    (.cons (v 1) (.cons (v 4) (.cons (v 0) .nil)))
  let sum : F 10 := PaperFormula.instantiate dedekindAdditionFormula
    (.cons (v 5) (.cons (v 0) (.cons (v 6) .nil)))
  exRat (v 5) (bd_and ratio (bd_ex (bd_and scale sum)))

set_option maxHeartbeats 750000 in
private theorem weightedValueFormula_realize (m j : ℕ) (P U E : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat m) (.cons (bSet.of_nat j) (.cons P (.cons U (.cons E
        (.cons (modelRationalNameCarrier B) (.cons (mulName B) (.cons (addName B) .nil))))))))
      weightedValueFormula DVec.nil = (E =ᴮ addCut U (scaleCut ((j : ℚ)/m) P)) := by
  simp only [weightedValueFormula,exRat_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_ex,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,DVec.nth,V_exists,dedekindScaleFormula_realize,dedekindAdditionFormula_realize]
  let α : ℚ := (j : ℚ)/m
  change (⨆ a : ℚ, boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat (Encodable.encode a)) (.cons (bSet.of_nat j) (.cons (bSet.of_nat m)
        (.cons (addName B) (.cons (mulName B) .nil))))) naturalRatioFormula DVec.nil ⊓
        (⨆ S : bSet B, (S =ᴮ scaleCut a P) ⊓ (E =ᴮ addCut U S))) = _
  have h (a : ℚ) : (⨆ S : bSet B, (S =ᴮ scaleCut a P) ⊓ (E =ᴮ addCut U S)) =
      (E =ᴮ addCut U (scaleCut a P)) := by
    apply le_antisymm
    · apply iSup_le
      intro S
      exact bSet.bv_trans inf_le_right (addCut_congr bSet.bv_refl inf_le_left)
    · exact le_iSup_of_le (scaleCut a P) (le_inf (le_top.trans bSet.bv_refl) le_rfl)
  simp only [naturalRatioFormula_checked,h]
  apply le_antisymm
  · apply iSup_le
    intro a
    by_cases ha : a = α
    · subst a
      exact inf_le_right
    · rw [truth,if_neg (Encodable.encode_injective.ne ha),bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le α (le_inf (by simp [truth,α]) le_rfl)

private def weightedGraphEntryFormula : F 6 :=
  let key : bounded_term L_ZFC 11 := pair' (v 4) (pair' (v 3) (pair' (v 2) (v 1)))
  let exactValue : F 11 := PaperFormula.instantiate weightedValueFormula
    (.cons (v 4) (.cons (v 3) (.cons (v 2) (.cons (v 1) (.cons (v 0)
      (.cons (v 8) (.cons (v 9) (.cons (v 10) .nil))))))))
  exNat (exNat (bd_ex (bd_ex (bd_ex
    (bd_and (mem' (v 2) (v 6)) (bd_and (mem' (v 1) (v 6))
      (bd_and (bd_equal (v 5) (pair' key (v 0))) exactValue)))))))

private abbrev weightedRow (m j : ℕ) (P U E : bSet B) : bSet B :=
  bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair P U))) E

set_option maxHeartbeats 1200000 in
private theorem weightedGraphEntryFormula_realize (z : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons (roundedCutCarrier B) (.cons (bSet.check rationalStrictOrderTable)
        (.cons (modelRationalNameCarrier B) (.cons (mulName B) (.cons (addName B) .nil))))))
      weightedGraphEntryFormula DVec.nil = (z ∈ᴮ modelWeightedAddGraph B) := by
  simp only [weightedGraphEntryFormula,exNat_realize,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_eq,V_exists,weightedValueFormula_realize]
  let R := roundedCutCarrier B
  let G := modelWeightedAddGraph B
  change (⨆ m : ℕ, ⨆ j : ℕ, ⨆ P : bSet B, ⨆ U : bSet B, ⨆ E : bSet B,
    (P ∈ᴮ R) ⊓ ((U ∈ᴮ R) ⊓ ((z =ᴮ weightedRow m j P U E) ⊓ (E =ᴮ addCut U (scaleCut ((j : ℚ)/m) P))))) =
    (z ∈ᴮ G)
  apply le_antisymm
  · apply iSup_le
    intro m
    apply iSup_le
    intro j
    apply iSup_le
    intro P
    apply iSup_le
    intro U
    apply iSup_le
    intro E
    let W := addCut U (scaleCut ((j : ℚ)/m) P)
    let Γ := (P ∈ᴮ R) ⊓ ((U ∈ᴮ R) ⊓ ((z =ᴮ weightedRow m j P U E) ⊓ (E =ᴮ W)))
    have hP : Γ ≤ P ∈ᴮ R := inf_le_left
    have hU : Γ ≤ U ∈ᴮ R := inf_le_right.trans inf_le_left
    have hz : Γ ≤ z =ᴮ weightedRow m j P U E := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hE : Γ ≤ E =ᴮ W := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hG : Γ ≤ weightedRow m j P U W ∈ᴮ G :=
      (modelWeightedAddGraph_eval m j P U hP hU).trans inf_le_right
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans hz (bSet.pair_congr bSet.bv_refl hE)))
      bSet.bv_refl hG
  · rw [bSet.mem_unfold]
    change (⨆ i : ℕ × ℕ × R.type × R.type, G.bval i ⊓ (z =ᴮ G.func i)) ≤ _
    apply iSup_le
    intro i
    let P := R.func i.2.2.1
    let U := R.func i.2.2.2
    let W := addCut U (scaleCut ((i.2.1 : ℚ)/i.1) P)
    let Γ := (R.bval i.2.2.1 ⊓ R.bval i.2.2.2) ⊓ (z =ᴮ weightedRow i.1 i.2.1 P U W)
    have hP : Γ ≤ P ∈ᴮ R :=
      bSet.mem_mk'' (x := R) (a := i.2.2.1) (inf_le_left.trans inf_le_left)
    have hU : Γ ≤ U ∈ᴮ R :=
      bSet.mem_mk'' (x := R) (a := i.2.2.2) (inf_le_left.trans inf_le_right)
    exact le_iSup_of_le i.1 (le_iSup_of_le i.2.1 (le_iSup_of_le P (le_iSup_of_le U
      (le_iSup_of_le W (le_inf hP (le_inf hU (le_inf (inf_le_right : Γ ≤ _) bSet.bv_refl)))))))

private def weightedGraphWithData : F 6 :=
  bd_all (bd_biimp (mem' (v 0) (v 6))
    (PaperFormula.instantiate weightedGraphEntryFormula
      (.cons (v 0) (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) .nil))))))))

/-- The weighted grid-addition table, with all carrier and arithmetic
arguments bound. The only argument names the proposed graph. -/
def modelWeightedAddGraphFormula : F 1 := bindGridArithmetic weightedGraphWithData

theorem modelWeightedAddGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G .nil)
      modelWeightedAddGraphFormula DVec.nil = (G =ᴮ modelWeightedAddGraph B) := by
  simp only [modelWeightedAddGraphFormula,bindGridArithmetic_realize,weightedGraphWithData,bd_biimp,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall,weightedGraphEntryFormula_realize]
  exact forall_iff_mem_eq _ _

#print axioms modelWeightedAddGraphFormula_realize

end A4NaturalFormula
