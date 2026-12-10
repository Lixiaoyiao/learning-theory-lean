import A4CHNamedIidProductSeries

/-! The recursively constructed probability graph agrees with the iid
cylinder calculation used by the finite training experiment. -/

open Lattice A4Borel A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1300000 in
theorem NamedIidProductSeries.cylinders {G : B} {X σ graph nulls : bSet B}
    {μ : NamedProbabilityCutReading G X σ graph nulls} (P : NamedIidProductSeries μ) (n : ℕ) :
    NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass (P.reading n).mass := by
  induction n with
  | zero =>
    intro E
    let Z := namedIidCarrier 0 X
    let D := G ⊓ (⨅ i : Fin 0, E i ∈ᴮ σ)
    have hEq : D ≤ namedIidCylinderEvent 0 Z E =ᴮ Z :=
      namedIidCylinderEvent_eq 0 X E (fun i => Fin.elim0 i)
    exact bSet.bv_trans ((le_inf inf_le_left hEq).trans ((P.reading 0).finite.congr _ _))
      (inf_le_left.trans (P.reading 0).one)
  | succ n ih =>
    intro E
    let Y := namedIidCarrier n X
    let τ := namedIidCylinderSigma n Y σ
    let Z := namedIidCarrier (n+1) X
    let F : Fin n → bSet B := E ∘ Fin.succ
    let D := G ⊓ (⨅ i : Fin (n+1), E i ∈ᴮ σ)
    let R := namedIidCylinderEvent (n+1) Z E
    let C := namedIidCylinderEvent n Y F
    let W := bSet.prod (E 0) C
    have hD : D ≤ G := inf_le_left
    have hE (i : Fin (n+1)) : D ≤ E i ∈ᴮ σ := inf_le_right.trans (iInf_le _ i)
    have hS (i : Fin (n+1)) : D ≤ E i ⊆ᴮ X := sigmaEvent_subset (hD.trans μ.finite.sigma) (hE i)
    have hC : D ≤ C ∈ᴮ τ := namedIidCylinder_mem_namedIidCylinderSigma n Y σ F (fun i => hE i.succ)
    have he : D ≤ R =ᴮ W := bSet.bv_trans (namedIidCylinderEvent_eq (n+1) X E hS)
      (bSet.prod_congr bSet.bv_refl (bSet.bv_symm (namedIidCylinderEvent_eq n X F (fun i => hS i.succ))))
    have hr : D ≤ (P.reading (n+1)).mass W =ᴮ nonnegativeMulCut (μ.mass (E 0)) ((P.reading n).mass C) :=
      (le_inf (le_inf hD (hE 0)) hC).trans (P.rectangles n (E 0) C)
    have ht : D ≤ (P.reading n).mass C =ᴮ namedIidCutProduct n (fun i => μ.mass (F i)) :=
      (le_inf hD (le_iInf fun i : Fin n => hE i.succ)).trans (ih F)
    exact bSet.bv_trans ((le_inf hD he).trans ((P.reading (n+1)).finite.congr _ _))
      (bSet.bv_trans hr (nonnegativeMulCut_congr_on bSet.bv_refl ht))

#print axioms NamedIidProductSeries.cylinders
end A4CH
