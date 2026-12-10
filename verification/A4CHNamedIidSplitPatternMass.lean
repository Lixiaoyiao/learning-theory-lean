import A4CHNamedIidSplitMass

/-! Exact independent masses for the reindexed tuple cylinders
formed from the named base Bayes equality pattern cells. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1300000 in
theorem namedSplitPatternCylinder_mass {Γ : B} (r : ℕ)
    {S X σ τ ξ₁ ξ obs₁ lab₁ : bSet B} (t : Θ → bSet B)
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
    (p : Fin r → BayesPattern Θ) :
    Γ ≤ joint (namedSplitPatternCylinder r (namedSplitCarrier r S X) (fun _ => bSet.prod S X) (fun _ => obs₁)
      (fun _ => lab₁) (fun _ => t) p) =ᴮ namedIidCutProduct r
        (fun i => base (namedBayesPattern (bSet.prod S X) obs₁ lab₁ t (p i))) := by
  let Z := namedSplitCarrier r S X
  let E (i : Fin r) := namedBayesPattern (bSet.prod S X) obs₁ lab₁ t (p i)
  let CRect := namedSplitCylinder r Z (fun i => bSet.prod (A (p i)) (C (p i)))
  let cut (i : Fin r) := nonnegativeMulCut (μ (A (p i))) (ν (C (p i)))
  have hEq : Γ ≤ namedSplitCylinder r Z E =ᴮ CRect :=
    namedSplitCylinder_congr r Z E (fun i => bSet.prod (A (p i)) (C (p i))) (fun i => hFactors (p i))
  have hM : Γ ≤ joint CRect =ᴮ namedIidCutProduct r cut :=
    namedSplitCylinder_mass_rectangles r hμ hν htr hte hJoint hTr hTe hRect
      (fun i => A (p i)) (fun i => C (p i)) (fun i => hA (p i)) (fun i => hC (p i))
  have hRow (i : Fin r) : Γ ≤ base (E i) =ᴮ cut i :=
    bSet.bv_trans ((le_inf le_rfl (hFactors (p i))).trans (hBase.congr _ _))
      ((le_inf (le_inf le_rfl (hA (p i))) (hC (p i))).trans (hBaseRect _ _))
  exact bSet.bv_trans ((le_inf le_rfl hEq).trans (hJoint.congr (namedSplitCylinder r Z E) CRect))
    (bSet.bv_trans hM (namedIidCutProduct_congr_on r cut (fun i => base (E i)) (fun i => bSet.bv_symm (hRow i))))

#print axioms namedSplitPatternCylinder_mass

end A4CH
