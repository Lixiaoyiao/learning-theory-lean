import A4CHNamedIidSigmaStep
import A4CHNamedProductReferenceProbability

/-! Genuine arbitrary named Borel product probability graphs, including
all finite powers of a single probability and their iid cylinder law. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Evaluate the independent cylinder law at arbitrary graph entries,
using functionality to identify them with the chosen readings. -/
theorem namedIidCylinderGraphLaw_of_readings {G : B} {r : ℕ} {X Z σ graph nulls jg jn : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G Z (namedIidCylinderSigma r Z σ) jg jn)
    (hμ : G ≤ bSet.is_func graph) (hν : G ≤ bSet.is_func jg)
    (h : NamedIidCylinderLaw G r Z σ μ.mass ν.mass) :
    NamedIidCylinderGraphLaw G r Z σ graph jg := by
  intro E p a
  let W := namedIidCylinderEvent r Z E
  let D := G ⊓ (⨅ i, (E i ∈ᴮ σ) ⊓ (bSet.pair (E i) (p i) ∈ᴮ graph)) ⊓ (bSet.pair W a ∈ᴮ jg)
  have hDG : D ≤ G := inf_le_left.trans inf_le_left
  have hE (i : Fin r) : D ≤ (E i ∈ᴮ σ) ⊓ (bSet.pair (E i) (p i) ∈ᴮ graph) :=
    inf_le_left.trans (inf_le_right.trans (iInf_le _ i))
  have hEq (i : Fin r) : D ≤ p i =ᴮ μ.mass (E i) :=
    bSet.eq_of_is_func_of_eq (hDG.trans hμ) bSet.bv_refl ((hE i).trans inf_le_right)
      ((le_inf hDG ((hE i).trans inf_le_left)).trans (μ.lookup _))
  have hW : D ≤ W ∈ᴮ namedIidCylinderSigma r Z σ :=
    namedIidCylinder_mem_namedIidCylinderSigma r Z σ E (fun i => (hE i).trans inf_le_left)
  have hV : D ≤ a =ᴮ ν.mass W :=
    bSet.eq_of_is_func_of_eq (hDG.trans hν) bSet.bv_refl inf_le_right ((le_inf hDG hW).trans (ν.lookup _))
  exact bSet.bv_trans hV (bSet.bv_trans
    ((le_inf hDG (le_iInf (fun i => (hE i).trans inf_le_left))).trans (h E))
    (bSet.bv_symm (namedIidCutProduct_congr_on r p (fun i => μ.mass (E i)) hEq)))

set_option maxHeartbeats 1700000 in
theorem NamedProbabilityCutReading.iid_exists {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hμ : G ≤ bSet.is_func graph) (r : ℕ) :
    let Z := namedIidCarrier r X
    let ρ := namedIidCylinderSigma r Z σ
    ∃ jg jn, ∃ J : NamedProbabilityCutReading G Z ρ jg jn,
      NamedProbabilityCutGraph G Z ρ jg jn ∧ NamedIidCylinderLaw G r Z σ μ.mass J.mass ∧
      NamedIidCylinderGraphLaw G r Z σ graph jg := by
  induction r with
  | zero =>
    let Z := namedIidCarrier 0 X
    let ρ := namedIidCylinderSigma 0 Z σ
    have hρ : G ≤ sigmaFamilyValue Z ρ := le_top.trans (namedIidCylinderSigma_sigma 0 _ _)
    have h0 : G ≤ (∅ : bSet B) ∈ᴮ Z := bSet.mem_singleton_of_eq bSet.bv_refl
    obtain ⟨jg,jn,J,hJ,hGraph⟩ := namedDiracProbability_exists hρ (∅ : bSet B) h0
    have hCyl : NamedIidCylinderLaw G 0 Z σ μ.mass J.mass := by
      intro E
      have hEq : G ≤ namedIidCylinderEvent 0 Z E =ᴮ Z :=
        namedIidCylinderEvent_eq 0 X E (fun i => Fin.elim0 i)
      exact inf_le_left.trans (bSet.bv_trans ((le_inf le_rfl hEq).trans (J.finite.congr _ _)) J.one)
    exact ⟨jg,jn,J,hGraph,hCyl,namedIidCylinderGraphLaw_of_readings μ J hμ (hGraph.function.trans (inf_le_left.trans inf_le_left)) hCyl⟩
  | succ r ih =>
    let Y := namedIidCarrier r X
    let τ := namedIidCylinderSigma r Y σ
    let Z := namedIidCarrier (r+1) X
    let ρ := namedIidCylinderSigma (r+1) Z σ
    obtain ⟨tg,tn,T,hTG,hT,_⟩ := ih
    have hFun := hTG.function.trans (inf_le_left.trans inf_le_left)
    let U := namedProductReferenceReading μ T hFun
    have hRect := namedProductReference_rectangle μ T hFun
    have hSub : G ≤ ρ ⊆ᴮ namedProductBorel X Y σ τ := namedIidCylinderSigma_succ_subset r μ.finite.sigma
    have hρ : G ≤ sigmaFamilyValue Z ρ := le_top.trans (namedIidCylinderSigma_sigma _ _ _)
    obtain ⟨jg,jn,J,hJ,hGraph⟩ := U.exists_restrict_sigma hρ hSub
    have hCyl : NamedIidCylinderLaw G (r+1) Z σ μ.mass J.mass := by
      intro E
      let D := G ⊓ (⨅ i, E i ∈ᴮ σ)
      let F := E ∘ Fin.succ
      let W := namedIidCylinderEvent (r+1) Z E
      let V := namedIidCylinderEvent r Y F
      let P := bSet.prod (E 0) V
      have hDG : D ≤ G := inf_le_left
      have hE (i : Fin (r+1)) : D ≤ E i ∈ᴮ σ := inf_le_right.trans (iInf_le _ i)
      have hES (i : Fin (r+1)) : D ≤ E i ⊆ᴮ X := sigmaEvent_subset (hDG.trans μ.finite.sigma) (hE i)
      have hV : D ≤ V ∈ᴮ τ := namedIidCylinder_mem_namedIidCylinderSigma r Y σ F (fun i => hE i.succ)
      have hP : D ≤ W =ᴮ P :=
        bSet.bv_trans (namedIidCylinderEvent_eq (r+1) X E hES)
          (bSet.prod_congr bSet.bv_refl (bSet.bv_symm (namedIidCylinderEvent_eq r X F (fun i => hES i.succ))))
      have hTail : D ≤ T.mass V =ᴮ namedIidCutProduct r (fun i => μ.mass (F i)) :=
        (le_inf hDG (le_iInf (fun i : Fin r => hE i.succ))).trans (hT F)
      have hU : D ≤ U.mass P =ᴮ nonnegativeMulCut (μ.mass (E 0)) (T.mass V) :=
        (le_inf (le_inf hDG (hE 0)) hV).trans (hRect _ _)
      change D ≤ J.mass W =ᴮ nonnegativeMulCut (μ.mass (E 0)) (namedIidCutProduct r (fun i => μ.mass (F i)))
      rw [hJ W]
      exact bSet.bv_trans ((le_inf hDG hP).trans (U.finite.congr _ _))
        (bSet.bv_trans hU (nonnegativeMulCut_congr_on bSet.bv_refl hTail))
    exact ⟨jg,jn,J,hGraph,hCyl,namedIidCylinderGraphLaw_of_readings μ J hμ (hGraph.function.trans (inf_le_left.trans inf_le_left)) hCyl⟩

#print axioms NamedProbabilityCutReading.iid_exists

end A4CH
