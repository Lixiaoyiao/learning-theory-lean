import A4FirstOrderRealConstants
import A4FirstOrderMeshFloor

/-! Canonical arithmetic witnesses in grid formulas and the exact
whole floor graph, including mixed Boolean-valued names. -/

open Fol Lattice A4BooleanReal A4RealFormula
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private exNat exNat_realize from A4FirstOrderNaturalAddition
open private addName mulName from A4FirstOrderNaturalNumberCodes
open private floorKey from A4BooleanGridArithmetic
open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- Bind the first variable by a formula that specifies its value. -/
def bindFirstName {n : ℕ} (spec : F 1) (body : F (n+1)) : F n :=
  bd_ex (bd_and (PaperFormula.instantiate spec (.cons (v 0) .nil)) body)

theorem bindFirstName_realize {n : ℕ} (spec : F 1) (body : F (n+1)) (data : DVec (bSet B) n) (canonical : bSet B)
    (h : ∀ w : bSet B, boolean_realize_bounded_formula (S := V B) (.cons w .nil) spec DVec.nil = (w =ᴮ canonical)) :
    boolean_realize_bounded_formula (S := V B) data (bindFirstName spec body) DVec.nil =
      boolean_realize_bounded_formula (S := V B) (.cons canonical data) body DVec.nil := by
  simp only [bindFirstName,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,h,V_exists]
  exact le_antisymm (iSup_le fun w => B_ext_left_realize_bounded_formula body data w canonical)
    (le_iSup_of_le canonical (le_inf (le_top.trans bSet.bv_refl) le_rfl))

/-- Binds five arithmetic inputs. Their order in the body is real cuts,
strict rational order, rational tags, natural multiplication, natural addition. -/
def bindGridArithmetic {n : ℕ} (body : F (n+5)) : F n :=
  bindNaturalSemiring (bindFirstName boundRationalCarrierFormula
    (bindFirstName boundRationalOrderFormula (bindFirstName boundRoundedCutCarrierFormula body)))

theorem bindGridArithmetic_realize {n : ℕ} (body : F (n+5)) (data : DVec (bSet B) n) :
    boolean_realize_bounded_formula (S := V B) data (bindGridArithmetic body) DVec.nil =
      boolean_realize_bounded_formula (S := V B)
        (.cons (roundedCutCarrier B) (.cons (bSet.check rationalStrictOrderTable)
          (.cons (modelRationalNameCarrier B) (.cons (mulName B) (.cons (addName B) data))))) body DVec.nil := by
  unfold bindGridArithmetic
  rw [bindNaturalSemiring_realize,
    bindFirstName_realize _ _ _ _ boundRationalCarrierFormula_realize,
    bindFirstName_realize _ _ _ _ boundRationalOrderFormula_realize,
    bindFirstName_realize _ _ _ _ boundRoundedCutCarrierFormula_realize]

private def floorGraphEntryFormula : F 6 :=
  let tag : F 9 := bd_equal (v 3) (pair' (pair' (v 2) (v 0)) (v 1))
  let isFloor : F 9 := PaperFormula.instantiate nonnegativeMeshFloorFormula
    (.cons (v 2) (.cons (v 1) (.cons (v 0) (.cons (v 4) (.cons (v 6) (.cons (v 5)
      (.cons (v 8) (.cons (v 7) .nil))))))))
  exNat (exNat (bd_ex (bd_and tag isFloor)))

private theorem floorGraphEntryFormula_realize (z : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons (roundedCutCarrier B) (.cons (bSet.check rationalStrictOrderTable)
        (.cons (modelRationalNameCarrier B) (.cons (mulName B) (.cons (addName B) .nil))))))
      floorGraphEntryFormula DVec.nil = (z ∈ᴮ modelFloorGraph B) := by
  simp only [floorGraphEntryFormula,exNat_realize,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term_pair',boolean_realize_bounded_formula,boolean_realize_bounded_term,
    DVec.nth,V_eq,V_exists,nonnegativeMeshFloorFormula_realize _ _ _ _ canonicalRationalOrder_tags]
  let G := modelFloorGraph B
  let R := roundedCutCarrier B
  change (⨆ m : ℕ, ⨆ j : ℕ, ⨆ C : bSet B, (z =ᴮ floorKey (m,j) C) ⊓
    (floorKey (m,j) C ∈ᴮ G)) = (z ∈ᴮ G)
  apply le_antisymm
  · apply iSup_le
    intro m
    apply iSup_le
    intro j
    apply iSup_le
    intro C
    exact bSet.mem_congr (bSet.bv_symm inf_le_left) bSet.bv_refl inf_le_right
  · rw [bSet.mem_unfold]
    change (⨆ i : (ℕ × ℕ) × R.type, G.bval i ⊓ (z =ᴮ G.func i)) ≤ _
    apply iSup_le
    intro i
    have hg : G.bval i ⊓ (z =ᴮ G.func i) ≤ G.func i ∈ᴮ G :=
      bSet.mem_mk'' (x := G) (a := i) inf_le_left
    exact le_iSup_of_le i.1.1 (le_iSup_of_le i.1.2 (le_iSup_of_le (R.func i.2) (le_inf inf_le_right hg)))

private def floorGraphWithData : F 6 :=
  bd_all (bd_biimp (mem' (v 0) (v 6))
    (PaperFormula.instantiate floorGraphEntryFormula
      (.cons (v 0) (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) .nil))))))))

/-- The entire canonical floor table. No arithmetic or carrier is free. -/
def modelFloorGraphFormula : F 1 := bindGridArithmetic floorGraphWithData

theorem modelFloorGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G .nil)
      modelFloorGraphFormula DVec.nil = (G =ᴮ modelFloorGraph B) := by
  simp only [modelFloorGraphFormula,bindGridArithmetic_realize,floorGraphWithData,bd_biimp,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall,floorGraphEntryFormula_realize]
  exact forall_iff_mem_eq _ _

#print axioms bindGridArithmetic_realize
#print axioms modelFloorGraphFormula_realize

end A4NaturalFormula
