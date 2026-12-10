import A4BooleanDedekindCuts
import A4CHRealRatLess
import A4FormulaSubstitution

/-! Canonical rational cuts and the first-order strict comparison of
an internal real cut to a rational. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4RealFormula
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- The arguments are the proposed cut, rational endpoint, rational
carrier, and rational order. -/
def rationalPrincipalCutFormula : F 4 :=
  bd_and (subset'' (v 0) (v 2)) (bd_all (bd_imp (mem' (v 0) (v 3))
    (bd_biimp (mem' (v 0) (v 1)) (mem' (pair' (v 0) (v 2)) (v 4)))))

private theorem member_eq_imp {a b c : B} (h : a ⊓ b ≤ c) : a ≤ b ⟹ c :=
  _root_.deduction.mp h

theorem rationalPrincipalCutFormula_realize (C lt : bSet B) (q : ℚ)
    (hLt : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    boolean_realize_bounded_formula (S := V B)
      (.cons C (.cons (rationalTag q) (.cons (modelRationalNameCarrier B) (.cons lt .nil))))
      rationalPrincipalCutFormula .nil = (C =ᴮ checkedCut q) := by
  simp only [rationalPrincipalCutFormula,boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula,bd_biimp,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_forall]
  let Q := modelRationalNameCarrier B
  let E : bSet B := checkedCut q
  let V := (C ⊆ᴮ Q) ⊓ ⨅ a : bSet B, (a ∈ᴮ Q) ⟹
    biimp (a ∈ᴮ C) (bSet.pair a (rationalTag q) ∈ᴮ lt)
  change V = (C =ᴮ E)
  have hCmp : bSet.B_ext (fun a => biimp (a ∈ᴮ C) (bSet.pair a (rationalTag q) ∈ᴮ lt)) :=
    bSet.B_ext_inf
      (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ := bSet.B_ext_pair_mem_left))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_left) (h₂ := bSet.B_ext_mem_left))
  have h := bSet.bounded_forall (v := Q) (h_congr := hCmp)
  have hBound :
      (⨅ a : bSet B, (a ∈ᴮ Q) ⟹ biimp (a ∈ᴮ C) (bSet.pair a (rationalTag q) ∈ᴮ lt)) =
        (⨅ a : ℚ, biimp (rationalTag a ∈ᴮ C) (rationalTag a ∈ᴮ E)) := by
    rw [← h]
    change (⨅ a : ℚ, (⊤ : B) ⟹ biimp (rationalTag a ∈ᴮ C) (bSet.pair (rationalTag a) (rationalTag q) ∈ᴮ lt)) = _
    simp only [top_imp,hLt,E,checkedCut_mem]
  change ((C ⊆ᴮ Q) ⊓ _) = (C =ᴮ E)
  rw [hBound]
  apply le_antisymm
  · apply bSet.subset_ext
    · apply cutSubset_of_checked inf_le_left
      intro a
      exact (le_inf (inf_le_left.trans (inf_le_right.trans ((iInf_le _ a).trans biimp_mp))) inf_le_right).trans bv_imp_elim
    · apply cutSubset_of_checked (le_top.trans (cutName_subset _))
      intro a
      exact (le_inf (inf_le_left.trans (inf_le_right.trans ((iInf_le _ a).trans biimp_mpr))) inf_le_right).trans bv_imp_elim
  · refine le_inf ?_ (le_iInf fun a => ?_)
    · exact (bSet.B_ext_subset_left E C)
        |> fun h => (le_inf (bSet.bv_symm le_rfl) (le_top.trans (cutName_subset _))).trans h
    · apply le_inf
      · exact member_eq_imp (bSet.mem_congr bSet.bv_refl inf_le_left inf_le_right)
      · exact member_eq_imp (bSet.mem_congr bSet.bv_refl (bSet.bv_symm inf_le_left) inf_le_right)

/-- In order, the arguments are the real, the rational bound, the
real carrier, the rational carrier and the strict rational order. -/
def realRationalLessFormula : F 5 :=
  bd_and (mem' (v 0) (v 2)) (bd_and (mem' (v 1) (v 3))
    (bd_ex (bd_and
      (PaperFormula.instantiate rationalPrincipalCutFormula (.cons (v 0) (.cons (v 2) (.cons (v 4) (.cons (v 5) .nil)))))
      (bd_not (subset'' (v 0) (v 1))))))

theorem realRationalLessFormula_realize_checked (C lt : bSet B) (q : ℚ)
    (hLt : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    boolean_realize_bounded_formula (S := V B)
      (.cons C (.cons (rationalTag q) (.cons (roundedCutCarrier B) (.cons (modelRationalNameCarrier B) (.cons lt .nil)))))
      realRationalLessFormula .nil =
      (bSet.pair C (rationalTag q) ∈ᴮ modelRealRationalLessGraph B) := by
  simp only [realRationalLessFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_not,boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,DVec.nth,PaperFormula.realize_instantiate,
    DVec.map,rationalPrincipalCutFormula_realize _ lt q hLt,V_exists,modelRealRationalLessGraph_mem]
  have hq : (rationalTag q ∈ᴮ modelRationalNameCarrier B) = ⊤ :=
    top_unique (bSet.mem_mk' (modelRationalNameCarrier B) q)
  rw [hq,top_inf_eq]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro E
    exact (bSet.B_ext_neg (h := bSet.B_ext_subset_left)) E (checkedCut q)
  · exact le_iSup_of_le (checkedCut q) (le_inf bSet.bv_refl le_rfl)

#print axioms rationalPrincipalCutFormula_realize
#print axioms realRationalLessFormula_realize_checked
end A4RealFormula
