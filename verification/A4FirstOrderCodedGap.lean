import A4FirstOrderFamilyGap
import A4NullCoverValidity
import A4NullCoverBounded
import A4NullIdealModel

/-! The simultaneous coded null cardinal gap with its two checked arithmetic tables. -/

open LeanPapers.DirectSums.Risk Fol bSet
open scoped bSet Flypitch Cardinal

noncomputable section

private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i
private abbrev Name (I : Type) := bSet (RandomRealProbabilityAlgebra I)

private def validFormula {n : ℕ} (patterns code : bounded_term L_ZFC n) :
    bounded_formula L_ZFC n :=
  PaperFormula.instantiate binaryNullValidityFormula (DVec.cons patterns (DVec.cons code DVec.nil))

private def coversFormula {n : ℕ} (rows code real : bounded_term L_ZFC n) :
    bounded_formula L_ZFC n :=
  PaperFormula.instantiate binaryCoverageFormula (DVec.cons rows (DVec.cons code (DVec.cons real DVec.nil)))

/-- Free variables are the proposed cover function, the rows table, the forbidden
patterns table, and the ordinal index. -/
def namedCodedCoverFormula : bounded_formula L_ZFC 4 :=
  bd_and
    (bd_and (is_func_f.cast (by decide))
      (bd_all (bd_imp (mem' (v 0) (v 4))
        (bd_ex (bd_and (mem' (pair' (v 1) (v 0)) (v 2)) (validFormula (v 4) (v 0)))))))
    (bd_all (bd_imp (mem' (v 0) (Powerset ω'))
      (bd_ex (bd_and (mem' (v 0) (v 5))
        (bd_ex (bd_and (mem' (pair' (v 1) (v 0)) (v 3)) (coversFormula (v 4) (v 0) (v 2))))))))

theorem realize_namedCodedCoverFormula {I : Type} (x : PSet) (f : Name I) :
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
      (DVec.cons f (DVec.cons (bSet.check binaryCoverRows)
        (DVec.cons (bSet.check binaryForbiddenCoverPatterns) (DVec.cons (bSet.check x) DVec.nil))))
      namedCodedCoverFormula DVec.nil = namedCodeCover x f randomNullCodeValid randomNullCodeCovers := by
  simp only [namedCodedCoverFormula,validFormula,coversFormula,namedCodeCover,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_cast_bounded_formula,DVec.trunc,realize_is_func_f,PaperFormula.realize_instantiate,
    DVec.map,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term_Powerset',boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_forall,V_exists,
    binaryNullValidityFormula_realize,binaryCoverageFormula_realize]
  rfl

/-- A parameterized gap formula. Its free variables are the rows table,
the forbidden patterns table, and the ordinal index. -/
def codedNullGapFormula : bounded_formula L_ZFC 3 :=
  bd_and
    (bd_and (PaperFormula.instantiate uncountableOrdinalFormula (DVec.cons (v 2) DVec.nil))
      (bd_all (bd_not namedCodedCoverFormula)))
    (bd_ex (bd_and
      (bd_and (subset'' (v 0) (Powerset ω'))
        (PaperFormula.instantiate injects_into_f (DVec.cons (v 3) (DVec.cons (v 0) DVec.nil))))
      (bd_all (bd_not (bd_and (validFormula (v 3) (v 0))
        (bd_all (bd_imp (mem' (v 0) (v 2)) (coversFormula (v 3) (v 1) (v 0)))))))))

theorem realize_codedNullGapFormula {I : Type} (x : PSet) :
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
      (DVec.cons (bSet.check binaryCoverRows)
        (DVec.cons (bSet.check binaryForbiddenCoverPatterns) (DVec.cons (bSet.check x) DVec.nil)))
      codedNullGapFormula DVec.nil =
      (Ord (bSet.check x : Name I) ⊓ (larger_than bSet.omega (bSet.check x : Name I))ᶜ) ⊓
      (⨅ f : Name I, (namedCodeCover x f randomNullCodeValid randomNullCodeCovers)ᶜ) ⊓
      (⨆ T : Name I, (T ⊆ᴮ bv_powerset bSet.omega) ⊓ injects_into T (bSet.check x) ⊓
        ⨅ c : Name I, (randomNullCodeValid c ⊓
          (⨅ z : Name I, (z ∈ᴮ T) ⟹ randomNullCodeCovers c z))ᶜ) := by
  simp only [codedNullGapFormula,validFormula,coversFormula,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_subset',
    realize_namedCodedCoverFormula,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula,boolean_realize_bounded_term_Powerset',
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,V_forall,V_exists,
    realize_uncountableOrdinalFormula,realize_injects_into,
    binaryNullValidityFormula_realize,binaryCoverageFormula_realize]
  rfl

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type

/-- With its checked tables and preserved ω₁, the random model gives this
single first-order formula Boolean value one. -/
theorem randomModel_codedNullGapFormula_top :
    (⊤ : RandomRealProbabilityAlgebra Coordinates) ≤
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra Coordinates))
      (DVec.cons (bSet.check binaryCoverRows)
        (DVec.cons (bSet.check binaryForbiddenCoverPatterns)
          (DVec.cons (bSet.check (PSet.card_ex (Cardinal.aleph 1))) DVec.nil)))
      codedNullGapFormula DVec.nil := by
  rw [realize_codedNullGapFormula]
  exact le_inf (le_inf (le_inf (Ord_card_ex (Cardinal.aleph 1)) (randomModel_omega_lt_aleph_one Coordinates))
    (randomModel_coded_null_gap.trans (inf_le_left.trans inf_le_right)))
    (randomModel_coded_null_gap.trans inf_le_right)

#print axioms realize_codedNullGapFormula
#print axioms randomModel_codedNullGapFormula_top

end
