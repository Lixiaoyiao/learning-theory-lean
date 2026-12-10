import Flypitch4.Summary

/-! Simultaneous substitution of free variables in the Flypitch bounded syntax. -/

namespace PaperFormula

open Fol
open scoped Fol

universe u v

variable {L : Language.{u}}

/-- Substitute a term for every free variable of a bounded preterm. -/
def substTerm {n m : ℕ} (σ : Fin n → bounded_term L m) :
    {l : ℕ} → bounded_preterm L n l → bounded_preterm L m l
  | _, bd_var k => σ k
  | _, bd_func f => bd_func f
  | _, bd_app f t => bd_app (substTerm σ f) (substTerm σ t)

private def liftSubst {n m : ℕ} (σ : Fin n → bounded_term L m) :
    Fin (n+1) → bounded_term L (m+1) :=
  Fin.cases (bd_var 0) (fun i => lift_bounded_term1 (σ i))

/-- Simultaneous capture-avoiding substitution for bounded preformulas. -/
def substFormula : {n m l : ℕ} → (Fin n → bounded_term L m) →
    bounded_preformula L n l → bounded_preformula L m l
  | _, _, _, _, bd_falsum => bd_falsum
  | _, _, _, σ, bd_equal t₁ t₂ => bd_equal (substTerm σ t₁) (substTerm σ t₂)
  | _, _, _, _, bd_rel R => bd_rel R
  | _, _, _, σ, bd_apprel f t => bd_apprel (substFormula σ f) (substTerm σ t)
  | _, _, _, σ, bd_imp f₁ f₂ => bd_imp (substFormula σ f₁) (substFormula σ f₂)
  | _, _, _, σ, bd_all f => bd_all (substFormula (liftSubst σ) f)

variable {B : Type v} [CompleteBooleanAlgebra B] {S : bStructure L B}

private theorem realize_substTerm {n m : ℕ} {σ : Fin n → bounded_term L m}
    {x : DVec S m} {y : DVec S n}
    (h : ∀ i, boolean_realize_bounded_term x (σ i) DVec.nil = y.nth' i) :
    ∀ {l : ℕ} (t : bounded_preterm L n l) (xs : DVec S l),
      boolean_realize_bounded_term x (substTerm σ t) xs = boolean_realize_bounded_term y t xs
  | _, bd_var i, xs => by
    cases xs
    exact h i
  | _, bd_func _, _ => rfl
  | _, bd_app f t, xs => by
    simp only [substTerm,boolean_realize_bounded_term]
    rw [realize_substTerm h t DVec.nil,realize_substTerm h f]

private theorem realize_substFormula : ∀ {n m l : ℕ} {σ : Fin n → bounded_term L m}
    {x : DVec S m} {y : DVec S n},
    (∀ i, boolean_realize_bounded_term x (σ i) DVec.nil = y.nth' i) →
    ∀ (f : bounded_preformula L n l) (xs : DVec S l),
      boolean_realize_bounded_formula x (substFormula σ f) xs = boolean_realize_bounded_formula y f xs
  | _, _, _, _, _, _, _, bd_falsum, _ => rfl
  | _, _, _, _, _, _, h, bd_equal t₁ t₂, _ => by
    simp only [substFormula,boolean_realize_bounded_formula,realize_substTerm h]
  | _, _, _, _, _, _, _, bd_rel _, _ => rfl
  | _, _, _, _, _, _, h, bd_apprel f t, xs => by
    simp only [substFormula,boolean_realize_bounded_formula]
    rw [realize_substTerm h t DVec.nil,realize_substFormula h f]
  | _, _, _, _, _, _, h, bd_imp f₁ f₂, xs => by
    simp only [substFormula,boolean_realize_bounded_formula,realize_substFormula h]
  | _, _, _, σ, x, y, h, bd_all f, xs => by
    simp only [substFormula,boolean_realize_bounded_formula]
    apply iInf_congr
    intro a
    apply realize_substFormula (σ := liftSubst σ) (x := DVec.cons a x) (y := DVec.cons a y) _ f xs
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · change boolean_realize_bounded_term (DVec.cons a x) (σ k ↑ᵇ 1) DVec.nil = y.nth' k
      rw [boolean_realize_bounded_term_subst_lift,h]

/-- Instantiate a formula with one term per free variable. -/
def instantiate {n m : ℕ} (f : bounded_formula L n) (ts : DVec (bounded_term L m) n) :
    bounded_formula L m := substFormula ts.nth' f

@[simp]
theorem realize_instantiate {n m : ℕ} (f : bounded_formula L n) (ts : DVec (bounded_term L m) n)
    (x : DVec S m) :
    boolean_realize_bounded_formula x (instantiate f ts) DVec.nil =
      boolean_realize_bounded_formula
        (ts.map (fun t => boolean_realize_bounded_term x t DVec.nil)) f DVec.nil :=
  realize_substFormula (fun i =>
    (DVec.map_nth (fun t : bounded_term L m => boolean_realize_bounded_term x t DVec.nil)
      ts i.val i.isLt).symm) f DVec.nil

end PaperFormula
