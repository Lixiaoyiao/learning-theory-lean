import A4BooleanLearningAssembly

/-! Assemble the internal rule cuts into the asymptotic learning comparison. -/

open Fol Lattice LeanPapers.DirectSums.Risk A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section

namespace A4LearningCuts

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I

/-- The column count is a fixed natural-number schedule. At each sample
size the two rule formulas supply membership in the populated cut tables. -/
def sectionLearningRelations {I : Type} (product marginal : ℕ → A4SectionRisk.RiskCutNames I)
    (r : ℕ → ℕ) : CutRelations I :=
  booleanSectionLearningRelations product marginal r

theorem sectionLearningRelations_upper {I : Type} (product marginal : ℕ → A4SectionRisk.RiskCutNames I)
    (r : ℕ → ℕ) (n : ℕ) (q : ℚ) :
    (bSet.pair (bSet.of_nat n) (rationalNameTag q) ∈ᴮ (sectionLearningRelations product marginal r).upper) =
      A4SectionRisk.riskUpperValue (product n) (rationalNameTag q) :=
  weightedCutTable_mem (I := I) (fun k t => A4SectionRisk.riskUpperValue (product k) (rationalNameTag t)) n q

theorem sectionLearningRelations_lower {I : Type} (product marginal : ℕ → A4SectionRisk.RiskCutNames I)
    (r : ℕ → ℕ) (n : ℕ) (q : ℚ) :
    (bSet.pair (bSet.of_nat n) (rationalNameTag q) ∈ᴮ (sectionLearningRelations product marginal r).lower) =
      A4SectionRisk.riskLowerValue (marginal n) (rationalNameTag q) :=
  weightedCutTable_mem (I := I) (fun k t => A4SectionRisk.riskLowerValue (marginal k) (rationalNameTag t)) n q

/-- The upper cut table evaluates the per-target risk formula at its given
sample size and rational query. -/
theorem sectionLearningRelations_upper_formula {I : Type} (product marginal : ℕ → A4SectionRisk.RiskCutNames I)
    (r : ℕ → ℕ) (n : ℕ) (q : ℚ) :
    (bSet.pair (bSet.of_nat n) (rationalNameTag q) ∈ᴮ (sectionLearningRelations product marginal r).upper) =
      boolean_realize_bounded_formula (S := V (Algebra I)) ((product n).arguments (rationalNameTag q))
        riskUpperFormula DVec.nil :=
  (sectionLearningRelations_upper product marginal r n q).trans
    (riskUpperFormula_realize (product n) (rationalNameTag q)).symm

/-- The lower cut table evaluates the per-rule risk formula at its given
sample size and rational query. -/
theorem sectionLearningRelations_lower_formula {I : Type} (product marginal : ℕ → A4SectionRisk.RiskCutNames I)
    (r : ℕ → ℕ) (n : ℕ) (q : ℚ) :
    (bSet.pair (bSet.of_nat n) (rationalNameTag q) ∈ᴮ (sectionLearningRelations product marginal r).lower) =
      boolean_realize_bounded_formula (S := V (Algebra I)) ((marginal n).arguments (rationalNameTag q))
        riskLowerFormula DVec.nil :=
  (sectionLearningRelations_lower product marginal r n q).trans
    (riskLowerFormula_realize (marginal n) (rationalNameTag q)).symm

/-- The asymptotic comparator uses internal rule and target quantification
at each size via the section and finite-grid formulas. -/
theorem sectionLearningFormula_realize {I : Type} (product marginal : ℕ → A4SectionRisk.RiskCutNames I)
    (r : ℕ → ℕ) :
    let d := sectionLearningRelations product marginal r
    boolean_realize_bounded_formula (S := V (Algebra I))
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil =
      ⨅ e : {e : ℚ // 0 < e}, ⨆ m : ℕ, ⨅ n : ℕ,
        ((if m ≤ n then ⊤ else ⊥) : Algebra I) ⟹
          ⨆ (u : ℚ) (l : ℚ), A4SectionRisk.riskUpperValue (product n) (rationalNameTag u) ⊓
            A4SectionRisk.riskLowerValue (marginal n) (rationalNameTag l) ⊓
            (if u < e.val * min 1 ((r n:ℚ)*l) then ⊤ else ⊥) :=
  booleanSectionLearningFormula_realize product marginal r

#print axioms sectionLearningRelations_upper_formula
#print axioms sectionLearningRelations_lower_formula
#print axioms sectionLearningFormula_realize

end A4LearningCuts
