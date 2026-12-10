import A4FormulaSubstitution

/-! A closed first-order sentence witnessed by the coded-null family in the random model. -/

open Fol bSet
open scoped bSet Flypitch

noncomputable section

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Boolean value of coverage by a function whose values on the chosen
ordinal index belong to the given family of sets. -/
def namedFamilyCoverValue (x N f : bSet B) : B :=
  is_func f ⊓
    (⨅ i : bSet B, (i ∈ᴮ x) ⟹ ⨆ A : bSet B, (pair i A ∈ᴮ f) ⊓ (A ∈ᴮ N)) ⊓
    (⨅ z : bSet B, (z ∈ᴮ bv_powerset bSet.omega) ⟹
      ⨆ i : bSet B, (i ∈ᴮ x) ⊓ ⨆ A : bSet B, (pair i A ∈ᴮ f) ⊓ (z ∈ᴮ A))

/-- The family contains all countable sets of binary reals, omits one
small set, and admits no cover of the binary reals indexed by x. -/
def familyGapValue (x N : bSet B) : B :=
  (N ⊆ᴮ bv_powerset (bv_powerset bSet.omega)) ⊓
    (⨅ S : bSet B, ((S ⊆ᴮ bv_powerset bSet.omega) ⊓ injects_into S bSet.omega) ⟹ (S ∈ᴮ N)) ⊓
    (⨆ T : bSet B, (T ⊆ᴮ bv_powerset bSet.omega) ⊓ injects_into T x ⊓ ((T ∈ᴮ N)ᶜ)) ⊓
    (⨅ f : bSet B, (namedFamilyCoverValue x N f)ᶜ)

private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def atMostOmegaFormula : bounded_formula L_ZFC 1 :=
  PaperFormula.instantiate injects_into_f (DVec.cons ω' (DVec.cons (v 0) DVec.nil))

/-- The argument is an ordinal strictly larger than the naturals in cardinality. -/
def uncountableOrdinalFormula : bounded_formula L_ZFC 1 :=
  bd_and Ord_f (bd_not (PaperFormula.instantiate at_most_f (DVec.cons (v 0) (DVec.cons ω' DVec.nil))))

private theorem realize_atMostOmegaFormula (x : V B) :
    boolean_realize_bounded_formula (DVec.cons x DVec.nil) atMostOmegaFormula DVec.nil =
      injects_into x bSet.omega := by
  simp only [atMostOmegaFormula,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,realize_injects_into]

theorem realize_uncountableOrdinalFormula (x : V B) :
    boolean_realize_bounded_formula (DVec.cons x DVec.nil) uncountableOrdinalFormula DVec.nil =
      Ord x ⊓ (larger_than bSet.omega x)ᶜ := by
  simp only [uncountableOrdinalFormula,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_not,Ord_f_is_Ord,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,realize_at_most_f]

/-- The free variables are the proposed function, the family, and the index ordinal. -/
def namedFamilyCoverFormula : bounded_formula L_ZFC 3 :=
  bd_and
    (bd_and (is_func_f.cast (by decide))
      (bd_all (bd_imp (mem' (v 0) (v 3))
        (bd_ex (bd_and (mem' (pair' (v 1) (v 0)) (v 2)) (mem' (v 0) (v 3)))))))
    (bd_all (bd_imp (mem' (v 0) (Powerset ω'))
      (bd_ex (bd_and (mem' (v 0) (v 4))
        (bd_ex (bd_and (mem' (pair' (v 1) (v 0)) (v 3)) (mem' (v 2) (v 0))))))))

theorem realize_namedFamilyCoverFormula (x N f : V B) :
    boolean_realize_bounded_formula (DVec.cons f (DVec.cons N (DVec.cons x DVec.nil)))
      namedFamilyCoverFormula DVec.nil = namedFamilyCoverValue x N f := by
  simp only [namedFamilyCoverFormula,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_ex,boolean_realize_cast_bounded_formula,DVec.trunc,realize_is_func_f,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term_Powerset',boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_forall,V_exists]
  rfl

/-- The free variables are the family and its indexing ordinal. -/
def familyGapFormula : bounded_formula L_ZFC 2 :=
  bd_and
    (bd_and
      (bd_and
        (subset'' (v 0) (Powerset (Powerset ω')))
        (bd_all (bd_imp
          (bd_and (subset'' (v 0) (Powerset ω')) (atMostOmegaFormula.cast (by decide)))
          (mem' (v 0) (v 1)))))
      (bd_ex (bd_and
        (bd_and (subset'' (v 0) (Powerset ω'))
          (PaperFormula.instantiate injects_into_f (DVec.cons (v 2) (DVec.cons (v 0) DVec.nil))))
        (bd_not (mem' (v 0) (v 1))))))
    (bd_all (bd_not namedFamilyCoverFormula))

theorem realize_familyGapFormula (x N : V B) :
    boolean_realize_bounded_formula (DVec.cons N (DVec.cons x DVec.nil))
      familyGapFormula DVec.nil = familyGapValue x N := by
  simp only [familyGapFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_not,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula_subset',boolean_realize_cast_bounded_formula,DVec.trunc,
    PaperFormula.realize_instantiate,DVec.map,realize_atMostOmegaFormula,realize_namedFamilyCoverFormula,
    boolean_realize_bounded_formula,boolean_realize_bounded_term_Powerset',
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,
    realize_injects_into,V_forall,V_exists]
  rfl

/-- Some family of subsets of the binary reals contains every countable
subset, omits a set of cardinality at most that of an uncountable ordinal,
and cannot cover the binary reals with that same many members. -/
def familyGapSentence : sentence L_ZFC :=
  bd_ex (bd_ex (bd_and
    (PaperFormula.instantiate uncountableOrdinalFormula (DVec.cons (v 1) DVec.nil)) familyGapFormula))

theorem familyGapSentence_realize :
    boolean_realize_sentence (V B) familyGapSentence =
      ⨆ (x : bSet B), ⨆ (N : bSet B),
        (Ord x ⊓ (larger_than bSet.omega x)ᶜ) ⊓ familyGapValue x N := by
  change boolean_realize_bounded_formula (S := V B) DVec.nil familyGapSentence DVec.nil = _
  simp only [familyGapSentence,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,
    realize_uncountableOrdinalFormula,realize_familyGapFormula,V_exists]

#print axioms familyGapSentence_realize

end
