import A4SectionRiskCuts
import Flypitch4.ForcingCH

/-! The same rule-level risk formulas in the actual collapse model. -/

namespace A4SectionRisk

open Fol collapse_algebra
open scoped Flypitch

/-- In the collapse model, the common first-order cuts evaluate the
test-first rule predicates on the named data. -/
theorem collapseRiskCuts_realize (d : ModelRiskCutNames 𝔹_collapse) (u l : bSet 𝔹_collapse) :
    (boolean_realize_bounded_formula (S := V 𝔹_collapse) (d.arguments u)
      riskUpperFormula DVec.nil = riskUpperValue d u) ∧
    (boolean_realize_bounded_formula (S := V 𝔹_collapse) (d.arguments l)
      riskLowerFormula DVec.nil = riskLowerValue d l) :=
  ⟨riskUpperFormula_realize d u, riskLowerFormula_realize d l⟩

end A4SectionRisk
