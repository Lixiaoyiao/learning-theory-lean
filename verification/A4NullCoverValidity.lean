import A4NullCoverCodes

/-! The bounded set-theoretic formula for validity of a binary cylinder cover. -/

open LeanPapers.DirectSums.Risk
open Fol bSet
open scoped bSet Flypitch ENNReal

noncomputable section

private abbrev ForbiddenCoverPattern :=
  Σ k : ℕ, {F : Finset (List Bool) // (1/2:ℝ≥0∞)^k < binaryCoverCost F}

private def forbiddenPattern (k : ℕ) (F : Finset (List Bool)) : PSet :=
  PSet.mk F (fun p => PSet.ofNat (binaryCoverBitIndex k p.val))

/-- Each entry is a finite collection of activation bits that violate a budget
when all bits in the collection are present. -/
def binaryForbiddenCoverPatterns : PSet :=
  PSet.mk ForbiddenCoverPattern (fun x => forbiddenPattern x.1 x.2.val)

private theorem check_forbiddenPattern_subset {I : Type} (name : bSet (RandomRealProbabilityAlgebra I))
    (k : ℕ) (F : Finset (List Bool)) :
    ((bSet.check (forbiddenPattern k F) : bSet (RandomRealProbabilityAlgebra I)) ⊆ᴮ name) =
      ⨅ p : F, bSet.of_nat (binaryCoverBitIndex k p.val) ∈ᴮ name := by
  rw [bSet.subset_unfold]
  change (⨅ p : F, (⊤ : RandomRealProbabilityAlgebra I) ⟹
    bSet.of_nat (binaryCoverBitIndex k p.val) ∈ᴮ name) = _
  simp

/-- Validity is the Boolean value of the bounded set-theoretic statement that
no checked forbidden finite pattern is a subset of the code name. -/
theorem randomNullCodeValid_eq_bounded_formula {I : Type} (name : bSet (RandomRealProbabilityAlgebra I)) :
    randomNullCodeValid name =
      ⨅ p : bSet (RandomRealProbabilityAlgebra I),
        (p ∈ᴮ bSet.check binaryForbiddenCoverPatterns) ⟹ ((p ⊆ᴮ name)ᶜ) := by
  refine Eq.trans ?_ (bSet.bounded_forall
    (v := bSet.check binaryForbiddenCoverPatterns)
    (ϕ := fun p : bSet (RandomRealProbabilityAlgebra I) => (p ⊆ᴮ name)ᶜ)
    (h_congr := bSet.B_ext_neg (h := bSet.B_ext_subset_left)))
  change randomNullCodeValid name = ⨅ x : ForbiddenCoverPattern,
    (⊤ : RandomRealProbabilityAlgebra I) ⟹
      (((bSet.check (forbiddenPattern x.1 x.2.val) : bSet (RandomRealProbabilityAlgebra I)) ⊆ᴮ name)ᶜ)
  simp only [top_imp,check_forbiddenPattern_subset]
  unfold randomNullCodeValid binaryCoverValidValue
  apply le_antisymm
  · refine le_iInf fun x => ?_
    have h := (iInf_le (fun k : ℕ => ⨅ F : Finset (List Bool),
      if (1/2:ℝ≥0∞)^k < binaryCoverCost F then
        (⨅ p : F, bSet.of_nat (binaryCoverBitIndex k p.val) ∈ᴮ name)ᶜ else ⊤) x.1).trans
      (iInf_le _ x.2.val)
    simpa only [x.2.property,if_true] using h
  · refine le_iInf fun k => le_iInf fun F => ?_
    by_cases h : (1/2:ℝ≥0∞)^k < binaryCoverCost F
    · simpa only [h,if_true] using iInf_le
        (fun x : ForbiddenCoverPattern =>
          (⨅ p : x.2.val, bSet.of_nat (binaryCoverBitIndex x.1 p.val) ∈ᴮ name)ᶜ) ⟨k,⟨F,h⟩⟩
    · simp only [h,if_false,le_top]

/-- The two free variables are the finite-pattern table and the code. -/
def binaryNullValidityFormula : bounded_formula L_ZFC 2 :=
  bd_all (bd_imp (mem' (bd_var ⟨0,by decide⟩) (bd_var ⟨1,by decide⟩))
    (bd_not (subset'' (bd_var ⟨0,by decide⟩) (bd_var ⟨2,by decide⟩))))

/-- The actual first-order formula has the same Boolean value on the checked
pattern table and any code name. -/
theorem binaryNullValidityFormula_realize {I : Type} (name : bSet (RandomRealProbabilityAlgebra I)) :
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
      (DVec.cons (bSet.check binaryForbiddenCoverPatterns) (DVec.cons name DVec.nil))
      binaryNullValidityFormula DVec.nil = randomNullCodeValid name := by
  rw [randomNullCodeValid_eq_bounded_formula]
  simp only [binaryNullValidityFormula,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_formula_not,boolean_realize_bounded_term,DVec.nth,V_forall]
  rfl

#print axioms randomNullCodeValid_eq_bounded_formula
#print axioms binaryNullValidityFormula_realize

end
