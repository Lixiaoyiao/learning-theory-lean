import A4CHNamedBayesCylinderGeometry
import A4CHNamedBayesRiskCut

/-! The exact iid Bayes cap under the cylinder law of the actual named
reference measure and the product experiment's typed graph readings. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

abbrev namedSinglePatternMass (Z obs lab : bSet B) (t : Θ → bSet B) (μ : bSet B → bSet B)
    (p : BayesPattern Θ) : bSet B := μ (namedBayesPattern Z obs lab t p)

abbrev namedIidPatternMass (r : ℕ) (Z obs lab : bSet B) (t : Θ → bSet B) (ν : bSet B → bSet B)
    (q : BayesPattern (Fin r → Θ)) : bSet B :=
  ν (namedBayesPattern Z obs lab (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q)

abbrev namedIidCylinderMass (r : ℕ) (Z Z₁ obs lab : bSet B) (t : Θ → bSet B) (ν : bSet B → bSet B)
    (p : Fin r → BayesPattern Θ) : bSet B :=
  ν (namedIidPatternCylinder r Z (fun _ => Z₁) (fun _ => obs) (fun _ => lab) (fun _ => t) p)

set_option maxHeartbeats 1900000 in
/-- In the actual named iid experiment, discard empty cells using finite
probability congruence. The only product-law input concerns the actual
cylinder masses, independently of the Bayes weights and target scores. -/
theorem namedIidBayesActualCylinder_cap {Γ : B} (r : ℕ) (π : RationalPrior Θ)
    (Z₁ obs₁ lab₁ S₁ Z obs lab S : bSet B) (t : Θ → bSet B)
    {μ ν : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ Z₁ S₁ μ) (hν : NamedFiniteCutLaw Γ Z S ν)
    (hBase : ∀ p : BayesPattern Θ, Γ ≤ namedBayesPattern Z₁ obs₁ lab₁ t p ∈ᴮ S₁)
    (hJoint : ∀ q : BayesPattern (Fin r → Θ), Γ ≤ namedBayesPattern Z obs lab
      (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q ∈ᴮ S)
    (hRead : HasNamedIidPatternReadings Γ r Z obs lab (fun _ => Z₁) (fun _ => obs₁) (fun _ => lab₁) (fun _ => t))
    (hCylinder : NamedRectangleUpperLaw Γ r (namedSinglePatternMass Z₁ obs₁ lab₁ t μ)
      (namedIidCylinderMass r Z Z₁ obs₁ lab₁ t ν))
    {c : ℚ} (hSingle : Γ ≤ finiteWeightedCut (bayesPatternWeight π)
      (namedSinglePatternMass Z₁ obs₁ lab₁ t μ) ⊆ᴮ checkedCut c) :
    Γ ≤ finiteWeightedCut (bayesPatternWeight (π.iid r)) (namedIidPatternMass r Z obs lab t ν) ⊆ᴮ
      checkedCut (c^r) := by
  let base := namedSinglePatternMass Z₁ obs₁ lab₁ t μ
  let rect := namedIidCylinderMass r Z Z₁ obs₁ lab₁ t ν
  let joint := namedIidPatternMass r Z obs lab t ν
  have hJT (q : BayesPattern (Fin r → Θ)) : Γ ≤ joint q ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl (hJoint q)).trans (hν.typed _)
  have hCells (p : Fin r → BayesPattern Θ) (hp : ∀ i, (p i).Valid) :
      Γ ≤ rect p =ᴮ joint (iidBayesPattern r p) :=
    (le_inf le_rfl (hRead.cylinder_eq_cell p hp)).trans (hν.congr _ _)
  have hInvalid (p : Fin r → BayesPattern Θ) (hp : ¬∀ i, (p i).Valid) :
      Γ ≤ rect p =ᴮ checkedCut 0 :=
    bSet.bv_trans ((le_inf le_rfl (hRead.invalid_eq_empty p hp)).trans (hν.congr _ _)) hν.empty
  have hMissing (q : BayesPattern (Fin r → Θ)) (hq : ¬∃ p, (∀ i, (p i).Valid) ∧ iidBayesPattern r p = q) :
      Γ ≤ joint q =ᴮ checkedCut 0 :=
    bSet.bv_trans ((le_inf le_rfl (hRead.missing_eq_empty q hq)).trans (hν.congr _ _)) hν.empty
  have hRT (p : Fin r → BayesPattern Θ) : Γ ≤ rect p ∈ᴮ roundedCutCarrier B := by
    by_cases hp : ∀ i, (p i).Valid
    · exact bSet.mem_congr (bSet.bv_symm (hCells p hp)) bSet.bv_refl (hJT (iidBayesPattern r p))
    · exact bSet.mem_congr (bSet.bv_symm (hInvalid p hp)) bSet.bv_refl (le_top.trans (checkedCut_typed 0))
  exact namedIidBayesExpectation_cap r π base rect joint hCylinder
    (fun p => (le_inf le_rfl (hBase p)).trans (hμ.typed _))
    (fun p => (le_inf le_rfl (hBase p)).trans (hμ.nonnegative _))
    (fun p => (le_inf le_rfl (hBase p)).trans (hμ.bounded _))
    hRT hJT hCells hInvalid hMissing hSingle

#print axioms namedIidBayesActualCylinder_cap

end A4CH
