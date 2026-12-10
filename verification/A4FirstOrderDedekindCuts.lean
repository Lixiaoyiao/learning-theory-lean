import A4BooleanDedekindCuts
import A4FormulaSubstitution

/-! Dedekind-real membership in the first-order language. The rational
carrier and strict rational order can be instantiated by their canonical graphs. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4RealFormula
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i
private def allIn {n : ℕ} (A : T (n+1)) (p : F (n+1)) : F n :=
  bd_all (bd_imp (mem' (v 0) A) p)
private def existsIn {n : ℕ} (A : T (n+1)) (p : F (n+1)) : F n :=
  bd_ex (bd_and (mem' (v 0) A) p)

private def lowerClosedFormula : F 3 :=
  allIn (v 2) (allIn (v 3)
    (bd_imp (mem' (pair' (v 0) (v 1)) (v 4)) (bd_imp (mem' (v 1) (v 2)) (mem' (v 0) (v 2)))))

private def noMaximumFormula : F 3 :=
  allIn (v 2) (bd_imp (mem' (v 0) (v 1))
    (existsIn (v 3) (bd_and (mem' (pair' (v 1) (v 0)) (v 4)) (mem' (v 0) (v 2)))))

/-- The arguments are the candidate, the rationals, and their strict order. -/
def roundedCutFormula : F 3 :=
  bd_and (bd_and (bd_and (bd_and (subset'' (v 0) (v 1))
    (existsIn (v 2) (mem' (v 0) (v 1))))
    (existsIn (v 2) (bd_not (mem' (v 0) (v 1))))) lowerClosedFormula) noMaximumFormula

private theorem checkedRat_forall (p : bSet B → B) (he : bSet.B_ext p) :
    (⨅ a : bSet B, (a ∈ᴮ modelRationalNameCarrier B) ⟹ p a) =
      ⨅ a : ℚ, p (rationalTag a) := by
  refine (bSet.bounded_forall (v := modelRationalNameCarrier B) (ϕ := p) (h_congr := he)).symm.trans ?_
  change (⨅ a : ℚ, (⊤ : B) ⟹ p (rationalTag a)) = _
  simp only [top_imp]

set_option maxHeartbeats 1600000 in
private theorem lowerClosed_checked (C lt : bSet B)
    (h : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    (⨅ b : bSet B, (b ∈ᴮ modelRationalNameCarrier B) ⟹
      (⨅ a : bSet B, (a ∈ᴮ modelRationalNameCarrier B) ⟹
        ((bSet.pair a b ∈ᴮ lt) ⟹ ((b ∈ᴮ C) ⟹ (a ∈ᴮ C))))) =
      ⨅ ab : {ab : ℚ × ℚ // ab.1 < ab.2}, (rationalTag ab.val.2 ∈ᴮ C) ⟹ (rationalTag ab.val.1 ∈ᴮ C) := by
  rw [checkedRat_forall _ (bSet.B_ext_iInf (h := fun a => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
    (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_right)
      (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ := bSet.B_ext_const)))))]
  have hEq (b : ℚ) := checkedRat_forall (B := B)
    (fun a => (bSet.pair a (rationalTag b) ∈ᴮ lt) ⟹ ((rationalTag b ∈ᴮ C) ⟹ (a ∈ᴮ C)))
    (bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_left)
      (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_left)))
  simp_rw [hEq,h]
  apply le_antisymm
  · apply le_iInf
    rintro ⟨⟨a,b⟩,hab⟩
    exact ((iInf_le _ b).trans (iInf_le _ a)).trans_eq (by simp only [if_pos hab,top_imp])
  · apply le_iInf
    intro b
    apply le_iInf
    intro a
    by_cases hab : a < b
    · rw [if_pos hab,top_imp]
      exact iInf_le _ (⟨(a,b),hab⟩ : {ab : ℚ × ℚ // ab.1 < ab.2})
    · simp [hab,_root_.imp]

private theorem noMaximum_checked (C lt : bSet B)
    (h : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    (⨅ a : bSet B, (a ∈ᴮ modelRationalNameCarrier B) ⟹
      ((a ∈ᴮ C) ⟹ (⨆ b : bSet B, (b ∈ᴮ modelRationalNameCarrier B) ⊓
        ((bSet.pair a b ∈ᴮ lt) ⊓ (b ∈ᴮ C))))) =
      ⨅ a : ℚ, (rationalTag a ∈ᴮ C) ⟹ (⨆ b : {b : ℚ // a < b}, rationalTag b.val ∈ᴮ C) := by
  rw [checkedRat_forall _ (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left)
    (h₂ := bSet.B_ext_iSup (h := fun b => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const))))]
  apply iInf_congr
  intro a
  congr 1
  rw [modelRationalNameCarrier_exists _ (bSet.B_ext_inf bSet.B_ext_pair_mem_right bSet.B_ext_mem_left)]
  simp only [h]
  apply le_antisymm
  · apply iSup_le
    intro b
    by_cases hab : a < b
    · rw [if_pos hab,top_inf_eq]
      exact le_iSup (fun b : {b : ℚ // a < b} => rationalTag b.val ∈ᴮ C) ⟨b,hab⟩
    · rw [if_neg hab,bot_inf_eq]
      exact bot_le
  · apply iSup_le
    intro b
    exact le_iSup_of_le b.val (by rw [if_pos b.property,top_inf_eq])

theorem roundedCutFormula_realize (C lt : bSet B)
    (h : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    boolean_realize_bounded_formula (S := V B) (.cons C (.cons (modelRationalNameCarrier B) (.cons lt .nil)))
      roundedCutFormula .nil = (C ∈ᴮ roundedCutCarrier B) := by
  rw [roundedCutCarrier_mem,roundedCutValue]
  simp only [roundedCutFormula,allIn,existsIn,lowerClosedFormula,noMaximumFormula,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula,boolean_realize_bounded_formula_subset',boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_forall,V_exists]
  rw [modelRationalNameCarrier_exists _ bSet.B_ext_mem_left,
    modelRationalNameCarrier_exists _ (bSet.B_ext_neg (h := bSet.B_ext_mem_left)),
    lowerClosed_checked C lt h,noMaximum_checked C lt h]

/-- The set of all rounded real cuts over the supplied rational field. -/
def roundedCutCarrierFormula : F 3 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate roundedCutFormula (.cons (v 0) (.cons (v 2) (.cons (v 3) .nil)))))

theorem roundedCutCarrierFormula_realize (R lt : bSet B)
    (h : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ lt) =
      if a < b then ⊤ else ⊥) :
    boolean_realize_bounded_formula (S := V B) (.cons R (.cons (modelRationalNameCarrier B) (.cons lt .nil)))
      roundedCutCarrierFormula .nil = (R =ᴮ roundedCutCarrier B) := by
  simp only [roundedCutCarrierFormula,bd_biimp,boolean_realize_bounded_formula,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,DVec.nth,PaperFormula.realize_instantiate,
    DVec.map,roundedCutFormula_realize _ lt h,V_forall]
  rw [bSet.eq_iff_subset_subset,bSet.subset_unfold',bSet.subset_unfold',iInf_inf_eq]

#print axioms roundedCutFormula_realize
#print axioms roundedCutCarrierFormula_realize
end A4RealFormula
