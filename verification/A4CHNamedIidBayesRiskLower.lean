import A4CHNamedBayesCylinderCap
import A4CHNamedCutProduct

/-! Every genuine iid cylinder probability identity yields the cut
arithmetic needed by the exact named product Bayes bound. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedIidCutProduct : (r : ℕ) → (Fin r → bSet B) → bSet B
  | 0, _ => checkedCut 1
  | r+1, C => nonnegativeMulCut (C 0) (namedIidCutProduct r (C ∘ Fin.succ))

theorem namedIidCutProduct_le_checked {Γ : B} (r : ℕ) (C : Fin r → bSet B) (a : Fin r → ℚ)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, Γ ≤ C i ⊆ᴮ checkedCut (a i)) :
    Γ ≤ namedIidCutProduct r C ⊆ᴮ checkedCut (∏ i, a i) := by
  induction r with
  | zero =>
    simp only [namedIidCutProduct, Finset.univ_eq_empty, Finset.prod_empty]
    exact bSet.subset_self
  | succ r ih =>
    rw [namedIidCutProduct, Fin.prod_univ_succ]
    exact nonnegativeMulCut_le_checked (ha 0) (Finset.prod_nonneg (fun i _ => ha i.succ))
      (h 0) (ih (C ∘ Fin.succ) (a ∘ Fin.succ) (fun i => ha i.succ) (fun i => h i.succ))

/-- The product probability identity on every measurable cylinder, on
the actual tuple carrier. This law concerns only the experiment inputs. -/
def NamedIidCylinderLaw (Γ : B) (r : ℕ) (Z S₁ : bSet B) (μ ν : bSet B → bSet B) : Prop :=
  ∀ E : Fin r → bSet B, Γ ⊓ (⨅ i, E i ∈ᴮ S₁) ≤
    ν (namedRelativeInter Z Z (namedIidCylinder r E)) =ᴮ namedIidCutProduct r (fun i => μ (E i))

variable {Θ : Type} [Fintype Θ]

omit [Fintype Θ] in
/-- Read the actual named iid cylinder law as a rectangular upper-bound
statement for the concrete Bayes pattern cells. -/
theorem NamedIidCylinderLaw.rectangleUpper {Γ : B} {r : ℕ} {Z S₁ : bSet B}
    {μ ν : bSet B → bSet B} (h : NamedIidCylinderLaw Γ r Z S₁ μ ν)
    (Z₁ obs lab : bSet B) (t : Θ → bSet B)
    (hMeas : ∀ p : BayesPattern Θ, Γ ≤ namedBayesPattern Z₁ obs lab t p ∈ᴮ S₁) :
    NamedRectangleUpperLaw Γ r (namedSinglePatternMass Z₁ obs lab t μ)
      (namedIidCylinderMass r Z Z₁ obs lab t ν) := by
  intro Δ hΔ a ha hUpper p
  let E (i : Fin r) := namedBayesPattern Z₁ obs lab t (p i)
  have hEq : Δ ≤ namedIidCylinderMass r Z Z₁ obs lab t ν p =ᴮ namedIidCutProduct r (fun i => μ (E i)) :=
    (le_inf hΔ (le_iInf (fun i => hΔ.trans (hMeas (p i))))).trans (h E)
  have hU : Δ ≤ namedIidCutProduct r (fun i => μ (E i)) ⊆ᴮ checkedCut (∏ i, a (p i)) :=
    namedIidCutProduct_le_checked r (fun i => μ (E i)) (fun i => a (p i)) (fun i => ha (p i))
      (fun i => hUpper (p i))
  exact bSet.bv_rw'' (bSet.bv_symm hEq) hU bSet.B_ext_subset_left

set_option maxHeartbeats 1800000 in
/-- The strict product-risk cut from the actual iid cylinder law, actual
tuple observation/value readings, and the test-first section data. -/
theorem riskLowerValue_of_namedIidFinitePrior {Γ : B}
    (d : ModelRiskCutNames B) (r : ℕ) (t : Θ → bSet B) (π : RationalPrior Θ)
    (Z₁ obs₁ lab₁ S₁ Z obs lab S : bSet B)
    {μ₁ ν μ : bSet B → bSet B} (hμ₁ : NamedFiniteCutLaw Γ Z₁ S₁ μ₁) (hν : NamedFiniteCutLaw Γ Z S ν)
    (hBase : ∀ p : BayesPattern Θ, Γ ≤ namedBayesPattern Z₁ obs₁ lab₁ t p ∈ᴮ S₁)
    (hJoint : ∀ q : BayesPattern (Fin r → Θ), Γ ≤ namedBayesPattern Z obs lab
      (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q ∈ᴮ S)
    (hRead : HasNamedIidPatternReadings Γ r Z obs lab (fun _ => Z₁) (fun _ => obs₁) (fun _ => lab₁) (fun _ => t))
    (hCylinder : NamedIidCylinderLaw Γ r Z S₁ μ₁ ν)
    (c u : ℚ) (hStrict : u < 1-c^r)
    (hSingle : Γ ≤ finiteWeightedCut (bayesPatternWeight π)
      (namedSinglePatternMass Z₁ obs₁ lab₁ t μ₁) ⊆ᴮ checkedCut c)
    (hTar : ∀ θ : Fin r → Θ, Γ ≤ atomicTupleName r (fun i => t (θ i)) ∈ᴮ d.targets)
    (hμ : NamedFiniteCutLaw Γ d.training d.trainComplete μ)
    (hOne : Γ ≤ μ d.training =ᴮ checkedCut 1) (trainBorel : bSet B)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNullIdeal : Γ ≤ A4CodedNull.sigmaIdealClosureValue d.trainNull)
    (hFloor : d.floor = modelFloorGraph B) (hR : d.reals = roundedCutCarrier B)
    (hTestFunc : Γ ≤ bSet.is_func d.testMeasure)
    (hTrainEval : ∀ E, Γ ⊓ (E ∈ᴮ d.trainComplete) ≤ bSet.pair E (μ E) ∈ᴮ d.trainMeasure)
    (hScores : ∀ rule m, 0 < m → Nonempty (NamedRuleBayesMesh (Γ ⊓ d.admissible rule)
      d rule (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) (π.iid r)
        (bayesPatternWeight (π.iid r)) μ m (namedIidPatternMass r Z obs lab t ν)))
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hAdd : d.addWeight = modelWeightedAddGraph B) (hCmp : d.gridLess = modelGridLessGraph B)
    (hOrder : ∀ j m : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) =
      if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hRat : ∀ q : ℚ, Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hLess : ∀ q : ℚ, u < q → Γ ≤ bSet.pair (rationalTag u) (rationalTag q) ∈ᴮ d.ratLess) :
    Γ ≤ riskLowerValue d (rationalTag u) := by
  have hCap := namedIidBayesActualCylinder_cap r π Z₁ obs₁ lab₁ S₁ Z obs lab S t hμ₁ hν
    hBase hJoint hRead (hCylinder.rectangleUpper Z₁ obs₁ lab₁ t hBase) hSingle
  exact riskLowerValue_of_namedFinitePriorBayes d (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i)))
    (π.iid r) (bayesPatternWeight (π.iid r)) (bayesPatternWeight_nonnegative _) hTar hμ hOne trainBorel
    hComplete hNullIdeal hFloor hR hTestFunc hTrainEval (c^r) u hStrict _ hCap hScores hNatZero hRealZero
    hAdd hCmp hOrder hSucc hRat hLess

#print axioms NamedIidCylinderLaw.rectangleUpper
#print axioms riskLowerValue_of_namedIidFinitePrior

end A4CH
