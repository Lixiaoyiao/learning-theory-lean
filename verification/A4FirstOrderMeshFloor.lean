import A4FirstOrderNaturalRatios
import A4FirstOrderPrincipalCuts

/-! Mesh floors for the first-order probability-grid trace. The formula
recognizes the checked mesh and output indices, and accepts arbitrary real names. -/

open Fol Lattice A4BooleanReal A4NaturalFormula
open scoped bSet Flypitch Classical

noncomputable section
namespace A4RealFormula
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

open private exNat exNat_realize from A4FirstOrderNaturalAddition
open private truth from A4LearningCutFormula
open private addName mulName natZero_eq_empty natEQ_checked from A4FirstOrderNaturalNumberCodes
open private floorWeight floorKey from A4BooleanGridArithmetic

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def atLeastMeshWitness : F 8 :=
  bd_and (PaperFormula.instantiate naturalRatioFormula
    (.cons (v 0) (.cons (v 2) (.cons (v 1) (.cons (v 6) (.cons (v 7) .nil))))))
    (bd_ex (bd_and (PaperFormula.instantiate rationalPrincipalCutFormula
      (.cons (v 0) (.cons (v 1) (.cons (v 5) (.cons (v 6) .nil)))))
      (subset'' (v 0) (v 4))))

/-- C is at least j/m. Arguments are m, j, C, rationals, strict rational
order, and the two natural operations. -/
def atLeastMeshFormula : F 7 :=
  bd_ex (bd_and (mem' (v 0) (v 4)) atLeastMeshWitness)

private def meshArguments (m j : ℕ) (C lt : bSet B) : DVec (bSet B) 7 :=
  .cons (bSet.of_nat m) (.cons (bSet.of_nat j) (.cons C
    (.cons (modelRationalNameCarrier B) (.cons lt (.cons (addName B) (.cons (mulName B) .nil))))))

set_option maxHeartbeats 1500000 in
theorem atLeastMeshFormula_realize (m j : ℕ) (C lt : bSet B)
    (hLt : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    boolean_realize_bounded_formula (S := V B) (meshArguments m j C lt)
      atLeastMeshFormula .nil = (checkedCut ((j : ℚ)/m) ⊆ᴮ C) := by
  have he := B_ext_left_realize_bounded_formula atLeastMeshWitness (meshArguments m j C lt)
  simp only [atLeastMeshFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,DVec.nth,V_exists]
  change (⨆ x : bSet B, (x ∈ᴮ modelRationalNameCarrier B) ⊓
    boolean_realize_bounded_formula (S := V B) (.cons x (meshArguments m j C lt)) atLeastMeshWitness .nil) = _
  rw [modelRationalNameCarrier_exists _ he]
  let a : ℚ := (j : ℚ)/m
  have step (q : ℚ) :
      boolean_realize_bounded_formula (S := V B) (.cons (rationalTag q) (meshArguments m j C lt))
        atLeastMeshWitness .nil =
        truth (Encodable.encode q = Encodable.encode a) ⊓ (checkedCut q ⊆ᴮ C) := by
    simp only [atLeastMeshWitness,meshArguments,PaperFormula.realize_instantiate,DVec.map,
      boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_subset',
      boolean_realize_bounded_term,DVec.nth,V_exists,rationalPrincipalCutFormula_realize _ lt q hLt]
    change boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat (Encodable.encode q)) (.cons (bSet.of_nat j) (.cons (bSet.of_nat m)
        (.cons (addName B) (.cons (mulName B) .nil))))) naturalRatioFormula .nil ⊓
      (⨆ E : bSet B, (E =ᴮ checkedCut q) ⊓ (E ⊆ᴮ C)) = _
    rw [naturalRatioFormula_checked]
    congr 1
    exact le_antisymm (iSup_le fun E => bSet.B_ext_subset_left E (checkedCut q))
      (le_iSup_of_le (checkedCut q) (le_inf bSet.bv_refl le_rfl))
  simp_rw [step]
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases h : q = a
    · subst q
      exact inf_le_right
    · rw [truth,if_neg (Encodable.encode_injective.ne h),bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le a (le_inf (by simp [truth]) le_rfl)

private def meshNextFormula : F 7 :=
  exNat (bd_and (PaperFormula.instantiate natSuccFormula (.cons (v 2) (.cons (v 0) .nil)))
    (PaperFormula.instantiate atLeastMeshFormula
      (.cons (v 1) (.cons (v 0) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 6) (.cons (v 7) .nil)))))))))

set_option maxHeartbeats 800000 in
private theorem meshNextFormula_realize (m j : ℕ) (C lt : bSet B)
    (hLt : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    boolean_realize_bounded_formula (S := V B) (meshArguments m j C lt)
      meshNextFormula .nil = (checkedCut (((j : ℚ)+1)/m) ⊆ᴮ C) := by
  simp only [meshNextFormula,exNat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,meshArguments,natSuccFormula_checked]
  have h (k : ℕ) := atLeastMeshFormula_realize m k C lt hLt
  change (⨆ k : ℕ, (if k = j+1 then ⊤ else ⊥) ⊓
    boolean_realize_bounded_formula (S := V B) (meshArguments m k C lt) atLeastMeshFormula .nil) = _
  simp_rw [h]
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_add]
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases h : k = j+1
    · subst k
      exact inf_le_right
    · rw [if_neg h,bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le (j+1) (le_inf (by rw [if_pos rfl]; exact le_top) le_rfl)

/-- Arguments are m, j, C, reals, rationals, rational order, addition
and multiplication. Values agree with the nonnegative floor, also at m=0. -/
def nonnegativeMeshFloorFormula : F 8 :=
  let data : DVec (bounded_term L_ZFC 8) 7 :=
    .cons (v 0) (.cons (v 1) (.cons (v 2) (.cons (v 4) (.cons (v 5) (.cons (v 6) (.cons (v 7) .nil))))))
  bd_and (mem' (v 2) (v 3))
    (bd_or (bd_and (bd_equal (v 0) ∅') (bd_equal (v 1) ∅'))
      (bd_and (bd_not (bd_equal (v 0) ∅'))
        (bd_and (bd_or (bd_equal (v 1) ∅') (PaperFormula.instantiate atLeastMeshFormula data))
          (bd_not (PaperFormula.instantiate meshNextFormula data)))))

set_option maxHeartbeats 1800000 in
theorem nonnegativeMeshFloorFormula_realize (m j : ℕ) (C lt : bSet B)
    (hLt : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat m) (.cons (bSet.of_nat j) (.cons C (.cons (roundedCutCarrier B)
        (.cons (modelRationalNameCarrier B) (.cons lt (.cons (addName B) (.cons (mulName B) .nil))))))))
      nonnegativeMeshFloorFormula .nil =
    (bSet.pair (bSet.pair (bSet.of_nat m) C) (bSet.of_nat j) ∈ᴮ modelFloorGraph B) := by
  rw [show bSet.pair (bSet.pair (bSet.of_nat m) C) (bSet.of_nat j) = floorKey (m,j) C from rfl,
    modelFloorGraph_mem]
  simp only [nonnegativeMeshFloorFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_not,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,boolean_realize_bounded_term_emptyset',
    DVec.nth,V_eq,natZero_eq_empty,natEQ_checked]
  change (C ∈ᴮ roundedCutCarrier B) ⊓
    ((truth (m = 0) ⊓ truth (j = 0)) ⊔ ((truth (m = 0))ᶜ ⊓
      ((truth (j = 0) ⊔ boolean_realize_bounded_formula (S := V B) (meshArguments m j C lt) atLeastMeshFormula .nil) ⊓
        (boolean_realize_bounded_formula (S := V B) (meshArguments m j C lt) meshNextFormula .nil)ᶜ))) = _
  rw [atLeastMeshFormula_realize m j C lt hLt,meshNextFormula_realize m j C lt hLt]
  by_cases hm : m = 0 <;> by_cases hj : j = 0 <;> simp [floorWeight,truth,hm,hj]

#print axioms nonnegativeMeshFloorFormula_realize
end A4RealFormula
