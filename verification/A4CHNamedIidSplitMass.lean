import A4CHNamedIidSplitBayesGeometry
import A4CHNamedCutProductInterchange
import A4CHNamedIidSigmaStep

/-! Exact cylinder masses in the split training/test iid experiment
whenever the coordinate events are measurable rectangles. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedSplitCylinder_congr {Γ : B} (r : ℕ) (Z : bSet B) (E F : Fin r → bSet B)
    (h : ∀ i, Γ ≤ E i =ᴮ F i) :
    Γ ≤ namedSplitCylinder r Z E =ᴮ namedSplitCylinder r Z F := by
  have aux (A C : Fin r → bSet B) (h : ∀ i, Γ ≤ A i =ᴮ C i) :
      Γ ≤ namedSplitCylinder r Z A ⊆ᴮ namedSplitCylinder r Z C := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedSplitCylinder_mem,namedSplitCylinder_mem]
    refine le_inf (inf_le_right.trans inf_le_left) ?_
    rw [← inf_assoc]
    unfold namedSplitCylinderValue
    rw [inf_iSup_eq']
    apply iSup_le
    intro a
    rw [inf_iSup_eq']
    apply iSup_le
    intro c
    exact le_iSup_of_le a (le_iSup_of_le c (le_inf (inf_le_right.trans inf_le_left)
      (le_iInf fun i => bSet.mem_congr bSet.bv_refl (inf_le_left.trans (inf_le_left.trans (h i)))
        (inf_le_right.trans (inf_le_right.trans (iInf_le _ i))))))
  exact bSet.subset_ext (aux E F h) (aux F E (fun i => bSet.bv_symm (h i)))

set_option maxHeartbeats 1600000 in
theorem namedSplitCylinder_mass_rectangles {Γ : B} (r : ℕ) {S X σ τ ξ : bSet B}
    {μ ν tr te joint : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ S σ μ) (hν : NamedFiniteCutLaw Γ X τ ν)
    (htr : NamedFiniteCutLaw Γ (namedIidCarrier r S) (namedIidCylinderSigma r (namedIidCarrier r S) σ) tr)
    (hte : NamedFiniteCutLaw Γ (namedIidCarrier r X) (namedIidCylinderSigma r (namedIidCarrier r X) τ) te)
    (hJoint : NamedFiniteCutLaw Γ (namedSplitCarrier r S X) ξ joint)
    (hTr : NamedIidCylinderLaw Γ r (namedIidCarrier r S) σ μ tr)
    (hTe : NamedIidCylinderLaw Γ r (namedIidCarrier r X) τ ν te)
    (hRect : NamedRectangleProductLaw Γ (namedIidCylinderSigma r (namedIidCarrier r S) σ)
      (namedIidCylinderSigma r (namedIidCarrier r X) τ) tr te joint)
    (A C : Fin r → bSet B) (hA : ∀ i, Γ ≤ A i ∈ᴮ σ) (hC : ∀ i, Γ ≤ C i ∈ᴮ τ) :
    Γ ≤ joint (namedSplitCylinder r (namedSplitCarrier r S X) (fun i => bSet.prod (A i) (C i))) =ᴮ
      namedIidCutProduct r (fun i => nonnegativeMulCut (μ (A i)) (ν (C i))) := by
  let U := namedIidCylinder r A
  let V := namedIidCylinder r C
  have hAS (i) := sigmaEvent_subset hμ.sigma (hA i)
  have hCX (i) := sigmaEvent_subset hν.sigma (hC i)
  have hU := namedIidCylinderEvent_eq r S A hAS
  have hV := namedIidCylinderEvent_eq r X C hCX
  have hUm : Γ ≤ U ∈ᴮ namedIidCylinderSigma r (namedIidCarrier r S) σ :=
    bSet.mem_congr hU bSet.bv_refl (namedIidCylinder_mem_namedIidCylinderSigma r _ _ _ hA)
  have hVm : Γ ≤ V ∈ᴮ namedIidCylinderSigma r (namedIidCarrier r X) τ :=
    bSet.mem_congr hV bSet.bv_refl (namedIidCylinder_mem_namedIidCylinderSigma r _ _ _ hC)
  have hUM : Γ ≤ tr U =ᴮ namedIidCutProduct r (fun i => μ (A i)) :=
    bSet.bv_trans ((le_inf le_rfl (bSet.bv_symm hU)).trans (htr.congr _ _)) ((le_inf le_rfl (le_iInf hA)).trans (hTr A))
  have hVM : Γ ≤ te V =ᴮ namedIidCutProduct r (fun i => ν (C i)) :=
    bSet.bv_trans ((le_inf le_rfl (bSet.bv_symm hV)).trans (hte.congr _ _)) ((le_inf le_rfl (le_iInf hC)).trans (hTe C))
  have hM := ((le_inf le_rfl (namedSplitCylinder_rectangles r S X A C hAS hCX)).trans
    (hJoint.congr _ _))
  exact bSet.bv_trans hM (bSet.bv_trans ((le_inf (le_inf le_rfl hUm) hVm).trans (hRect U V))
    (bSet.bv_trans (nonnegativeMulCut_congr_on hUM hVM)
      (bSet.bv_symm (le_top.trans (namedIidCutProduct_mul_interchange r _ _)))))

#print axioms namedSplitCylinder_congr
#print axioms namedSplitCylinder_mass_rectangles

end A4CH
