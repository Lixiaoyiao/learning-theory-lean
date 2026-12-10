import A4CHNamedIidSplitBayesSupport

/-! Tensorize the Bayes cap in the actual separately grouped training
and test iid experiment. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

set_option maxHeartbeats 3200000 in
/-- The actual split iid Bayes cap. Only the single-task equality
patterns need factorize as rectangles. General product integration and
cylinder extension assumptions are unnecessary for this mass comparison. -/
theorem namedSplitIidBayesExpectation_cap {Γ : B} (r : ℕ) (π : RationalPrior Θ)
    {S X σ τ ξ₁ ξ : bSet B} (obs₁ lab₁ obs lab : bSet B) (t : Θ → bSet B)
    {μ ν base tr te joint : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ S σ μ) (hν : NamedFiniteCutLaw Γ X τ ν)
    (hBase : NamedFiniteCutLaw Γ (bSet.prod S X) ξ₁ base)
    (htr : NamedFiniteCutLaw Γ (namedIidCarrier r S) (namedIidCylinderSigma r (namedIidCarrier r S) σ) tr)
    (hte : NamedFiniteCutLaw Γ (namedIidCarrier r X) (namedIidCylinderSigma r (namedIidCarrier r X) τ) te)
    (hJoint : NamedFiniteCutLaw Γ (namedSplitCarrier r S X) ξ joint)
    (hTr : NamedIidCylinderLaw Γ r (namedIidCarrier r S) σ μ tr)
    (hTe : NamedIidCylinderLaw Γ r (namedIidCarrier r X) τ ν te)
    (hBaseRect : NamedRectangleProductLaw Γ σ τ μ ν base)
    (hRect : NamedRectangleProductLaw Γ (namedIidCylinderSigma r (namedIidCarrier r S) σ)
      (namedIidCylinderSigma r (namedIidCarrier r X) τ) tr te joint)
    (A C : BayesPattern Θ → bSet B)
    (hA : ∀ p, Γ ≤ A p ∈ᴮ σ) (hC : ∀ p, Γ ≤ C p ∈ᴮ τ)
    (hFactors : ∀ p, Γ ≤ namedBayesPattern (bSet.prod S X) obs₁ lab₁ t p =ᴮ bSet.prod (A p) (C p))
    (hBorel₁ : ∀ p, Γ ≤ namedBayesPattern (bSet.prod S X) obs₁ lab₁ t p ∈ᴮ ξ₁)
    (hBorel : ∀ q : BayesPattern (Fin r → Θ), Γ ≤ namedBayesPattern (namedSplitCarrier r S X) obs lab
      (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q ∈ᴮ ξ)
    (hRead : HasNamedIidSplitPatternReadings Γ r (namedSplitCarrier r S X) obs lab
      (fun _ => bSet.prod S X) (fun _ => obs₁) (fun _ => lab₁) (fun _ => t))
    {c : ℚ} (hSingle : Γ ≤ finiteWeightedCut (bayesPatternWeight π)
      (fun p => base (namedBayesPattern (bSet.prod S X) obs₁ lab₁ t p)) ⊆ᴮ checkedCut c) :
    Γ ≤ finiteWeightedCut (bayesPatternWeight (π.iid r)) (fun q => joint (namedBayesPattern (namedSplitCarrier r S X) obs lab
      (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q)) ⊆ᴮ checkedCut (c^r) := by
  let Z₁ := bSet.prod S X
  let Z := namedSplitCarrier r S X
  let E₁ (p : BayesPattern Θ) := namedBayesPattern Z₁ obs₁ lab₁ t p
  let E (q : BayesPattern (Fin r → Θ)) := namedBayesPattern Z obs lab
    (fun θ : Fin r → Θ => atomicTupleName r (fun i => t (θ i))) q
  let P (p : Fin r → BayesPattern Θ) := namedSplitPatternCylinder r Z (fun _ => Z₁) (fun _ => obs₁) (fun _ => lab₁)
    (fun _ => t) p
  let L (p : BayesPattern Θ) := base (E₁ p)
  let M (q : BayesPattern (Fin r → Θ)) := joint (E q)
  let R (p : Fin r → BayesPattern Θ) := joint (P p)
  have hEval (p : Fin r → BayesPattern Θ) : Γ ≤ R p =ᴮ namedIidCutProduct r (fun i => L (p i)) :=
    namedSplitPatternCylinder_mass r t hμ hν hBase htr hte hJoint hTr hTe hBaseRect hRect A C hA hC hFactors p
  have support : SplitIidBayesMassSupport Γ r R M :=
    splitIidBayesMassSupport_of_readings r t hJoint hBorel hRead
  change Γ ≤ finiteWeightedCut (bayesPatternWeight (π.iid r)) M ⊆ᴮ checkedCut (c^r)
  have hBaseCap : Γ ≤ finiteWeightedCut (bayesPatternWeight π) L ⊆ᴮ checkedCut c := hSingle
  exact support.cap π hEval
    (fun p => (le_inf le_rfl (hBorel₁ p)).trans (hBase.typed _))
    (fun p => (le_inf le_rfl (hBorel₁ p)).trans (hBase.nonnegative _))
    (fun p => (le_inf le_rfl (hBorel₁ p)).trans (hBase.bounded _))
    hBaseCap

#print axioms namedSplitIidBayesExpectation_cap

end A4CH
