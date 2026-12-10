import A4FirstOrderWholeMeshFloor
import A4FirstOrderDedekindAddition

/-! The grid comparison uses the principal cut at 1 - q - 1/m.
Its whole graph is uniquely defined for arbitrary Boolean-valued names. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private exNat exNat_realize from A4FirstOrderNaturalAddition
open private exRat exRat_realize from A4RiskSeriesRepeatArithmetic
open private addName mulName from A4FirstOrderNaturalNumberCodes
open private truth from A4LearningCutFormula
open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic
open private gridLessKey from A4BooleanGridArithmetic

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private theorem iSup_eq_witness (q : ℚ) (f : ℚ → B) :
    (⨆ r : ℚ, (truth (r=q) : B) ⊓ f r) = f q := by
  apply le_antisymm
  · apply iSup_le
    intro r
    by_cases h : r = q
    · subst r
      exact inf_le_right
    · rw [truth,if_neg h,bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le q (le_inf (by simp [truth]) le_rfl)

private def inverseMeshFormula : F 4 :=
  exNat (bd_and (PaperFormula.instantiate (numeralFormula 1) (.cons (v 0) .nil))
    (PaperFormula.instantiate naturalRatioFormula
      (.cons (v 2) (.cons (v 0) (.cons (v 1) (.cons (v 4) (.cons (v 3) .nil)))))))

private theorem inverseMeshFormula_realize (m : ℕ) (δ : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat m) (.cons (rationalTag δ) (.cons (mulName B) (.cons (addName B) .nil))))
      inverseMeshFormula DVec.nil = truth (δ = 1/(m : ℚ)) := by
  simp only [inverseMeshFormula,exNat_realize,boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,
    DVec.map,boolean_realize_bounded_term,DVec.nth,numeralFormula_realize]
  change (⨆ a : ℕ, ((bSet.of_nat a : bSet B) =ᴮ bSet.of_nat 1) ⊓
      boolean_realize_bounded_formula (S := V B)
        (.cons (bSet.of_nat (Encodable.encode δ)) (.cons (bSet.of_nat a) (.cons (bSet.of_nat m)
          (.cons (addName B) (.cons (mulName B) .nil))))) naturalRatioFormula DVec.nil) = _
  rw [show (truth (δ = 1/(m : ℚ)) : B) =
      truth (Encodable.encode δ = Encodable.encode ((1 : ℚ)/m)) from
    congrArg (fun p => (truth p : B)) (propext ⟨fun h => congrArg Encodable.encode h,fun h => Encodable.encode_injective h⟩)]
  simp only [naturalRatioFormula_checked]
  apply le_antisymm
  · apply iSup_le
    intro a
    by_cases ha : a = 1
    · subst a
      exact inf_le_right
    · rw [bSet.of_nat_inj' ha,bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le 1 (le_inf (le_top.trans bSet.bv_refl) le_rfl)

private def addToOneEntry : F 5 :=
  PaperFormula.instantiate rationalAdditionCodeFormula
    (.cons (v 1) (.cons (v 2) (.cons (v 0) (.cons (v 4) (.cons (v 3) .nil)))))

private def addToOneFormula : F 4 :=
  bd_ex (bd_and
    (PaperFormula.instantiate (numeralFormula (Encodable.encode (1 : ℚ))) (.cons (v 0) .nil))
    addToOneEntry)

private theorem addToOneFormula_realize (u r : ℚ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (rationalTag u) (.cons (rationalTag r) (.cons (mulName B) (.cons (addName B) .nil))))
      addToOneFormula DVec.nil = truth (r = 1-u) := by
  let data := DVec.cons (rationalTag u) (.cons (rationalTag r) (.cons (mulName B) (.cons (addName B) .nil)))
  let a : bSet B := rationalTag (1 : ℚ)
  have he := B_ext_left_realize_bounded_formula addToOneEntry data
  have hc : boolean_realize_bounded_formula (S := V B) (.cons a data) addToOneEntry DVec.nil =
      truth (r = 1-u) := by
    simp only [addToOneEntry,PaperFormula.realize_instantiate,DVec.map,
      boolean_realize_bounded_term,DVec.nth,a,data,rationalAdditionCodeFormula_tags]
    congr 1
    exact propext ⟨fun h => (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using h),
      fun h => by simpa only [add_comm] using (eq_sub_iff_add_eq).mp h⟩
  simp only [addToOneFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,numeralFormula_realize,V_exists]
  rw [← hc]
  change (⨆ s : bSet B, (s =ᴮ a) ⊓ _) =
    boolean_realize_bounded_formula (S := V B) (.cons a data) addToOneEntry DVec.nil
  exact le_antisymm (iSup_le fun r => he r a) (le_iSup_of_le a (le_inf (le_top.trans bSet.bv_refl) le_rfl))

private def thresholdCutFormula : F 2 :=
  bd_ex (bd_and
    (PaperFormula.instantiate boundPrincipalCutFormula (.cons (v 0) (.cons (v 1) .nil)))
    (bd_not (subset'' (v 0) (v 2))))

private theorem thresholdCutFormula_realize (r : ℚ) (C : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons (rationalTag r) (.cons C .nil))
      thresholdCutFormula DVec.nil = (checkedCut r ⊆ᴮ C)ᶜ := by
  simp only [thresholdCutFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_not,boolean_realize_bounded_formula_subset',PaperFormula.realize_instantiate,
    DVec.map,boolean_realize_bounded_term,DVec.nth,V_exists,boundPrincipalCutFormula_realize]
  exact le_antisymm (iSup_le fun E => (bSet.B_ext_neg (h := bSet.B_ext_subset_left)) E (checkedCut r))
    (le_iSup_of_le (checkedCut r) (le_inf (le_top.trans bSet.bv_refl) le_rfl))

private def gridThresholdFormula : F 6 :=
  let inverse : F 7 := PaperFormula.instantiate inverseMeshFormula
    (.cons (v 1) (.cons (v 0) (.cons (v 5) (.cons (v 6) .nil))))
  let offset : F 8 := PaperFormula.instantiate rationalAdditionCodeFormula
    (.cons (v 4) (.cons (v 1) (.cons (v 0) (.cons (v 7) (.cons (v 6) .nil)))))
  let complement : F 9 := PaperFormula.instantiate addToOneFormula
    (.cons (v 1) (.cons (v 0) (.cons (v 7) (.cons (v 8) .nil))))
  let strict : F 9 := PaperFormula.instantiate thresholdCutFormula (.cons (v 0) (.cons (v 4) .nil))
  exRat (v 3) (bd_and inverse (exRat (v 4) (bd_and offset (exRat (v 5) (bd_and complement strict)))))

set_option maxHeartbeats 1000000 in
private theorem gridThresholdFormula_realize (m : ℕ) (q : ℚ) (C : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat m) (.cons C (.cons (rationalTag q) (.cons (modelRationalNameCarrier B)
        (.cons (mulName B) (.cons (addName B) .nil))))))
      gridThresholdFormula DVec.nil = (checkedCut (1-q-1/(m : ℚ)) ⊆ᴮ C)ᶜ := by
  simp only [gridThresholdFormula,exRat_realize,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,inverseMeshFormula_realize,
    rationalAdditionCodeFormula_tags,addToOneFormula_realize,thresholdCutFormula_realize,iSup_eq_witness]
  have h (δ u : ℚ) : (truth (q+δ=u) : B) = truth (u=q+δ) :=
    congrArg (fun p => (truth p : B)) (propext ⟨Eq.symm,Eq.symm⟩)
  simp only [h,iSup_eq_witness,sub_add_eq_sub_sub]

private def gridLessGraphEntryFormula : F 6 :=
  let tag : F 9 := bd_equal (v 3) (pair' (pair' (v 2) (v 1)) (v 0))
  let strict : F 9 := PaperFormula.instantiate gridThresholdFormula
    (.cons (v 2) (.cons (v 1) (.cons (v 0) (.cons (v 6) (.cons (v 7) (.cons (v 8) .nil))))))
  exNat (bd_ex (exRat (v 5) (bd_and tag (bd_and (mem' (v 1) (v 4)) strict))))

set_option maxHeartbeats 1300000 in
private theorem gridLessGraphEntryFormula_realize (z : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons z (.cons (roundedCutCarrier B) (.cons (bSet.check rationalStrictOrderTable)
        (.cons (modelRationalNameCarrier B) (.cons (mulName B) (.cons (addName B) .nil))))))
      gridLessGraphEntryFormula DVec.nil = (z ∈ᴮ modelGridLessGraph B) := by
  simp only [gridLessGraphEntryFormula,exNat_realize,boolean_realize_bounded_formula_ex,exRat_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,
    DVec.map,boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_eq,V_exists,gridThresholdFormula_realize]
  let G := modelGridLessGraph B
  let R := roundedCutCarrier B
  change (⨆ m : ℕ, ⨆ C : bSet B, ⨆ q : ℚ, (z =ᴮ gridLessKey (m,q) C) ⊓
    ((C ∈ᴮ R) ⊓ (checkedCut (1-q-1/(m : ℚ)) ⊆ᴮ C)ᶜ)) = (z ∈ᴮ G)
  have hRows : (⨆ m : ℕ, ⨆ C : bSet B, ⨆ q : ℚ, (z =ᴮ gridLessKey (m,q) C) ⊓
      ((C ∈ᴮ R) ⊓ (checkedCut (1-q-1/(m : ℚ)) ⊆ᴮ C)ᶜ)) =
      ⨆ m : ℕ, ⨆ C : bSet B, ⨆ q : ℚ, (z =ᴮ gridLessKey (m,q) C) ⊓
        (gridLessKey (m,q) C ∈ᴮ G) := by
    refine iSup_congr (fun m => iSup_congr (fun C => iSup_congr (fun q => ?_)))
    exact congrArg ((z =ᴮ gridLessKey (m,q) C) ⊓ ·) (modelGridLessGraph_mem m q C).symm
  rw [hRows]
  apply le_antisymm
  · apply iSup_le
    intro m
    apply iSup_le
    intro C
    apply iSup_le
    intro q
    exact bSet.mem_congr (bSet.bv_symm inf_le_left) bSet.bv_refl inf_le_right
  · rw [bSet.mem_unfold]
    change (⨆ i : (ℕ × ℚ) × R.type, G.bval i ⊓ (z =ᴮ G.func i)) ≤ _
    apply iSup_le
    intro i
    have hg : G.bval i ⊓ (z =ᴮ G.func i) ≤ G.func i ∈ᴮ G :=
      bSet.mem_mk'' (x := G) (a := i) inf_le_left
    exact le_iSup_of_le i.1.1 (le_iSup_of_le (R.func i.2) (le_iSup_of_le i.1.2 (le_inf inf_le_right hg)))

private def gridLessGraphWithData : F 6 :=
  bd_all (bd_biimp (mem' (v 0) (v 6))
    (PaperFormula.instantiate gridLessGraphEntryFormula
      (.cons (v 0) (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) .nil))))))))

/-- The full grid-bound comparison graph, with all arithmetic bound. -/
def modelGridLessGraphFormula : F 1 := bindGridArithmetic gridLessGraphWithData

theorem modelGridLessGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G .nil)
      modelGridLessGraphFormula DVec.nil = (G =ᴮ modelGridLessGraph B) := by
  simp only [modelGridLessGraphFormula,bindGridArithmetic_realize,gridLessGraphWithData,bd_biimp,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall,gridLessGraphEntryFormula_realize]
  exact forall_iff_mem_eq _ _

#print axioms modelGridLessGraphFormula_realize

end A4NaturalFormula
