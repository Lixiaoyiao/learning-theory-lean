import A4CHNamedSplitIidRiskLaws
import A4CHNamedIidSplitBayesGeometry
import A4CHNamedIidSplitCylinders
import A4CHNamedIidSplitMass

/-! Every Bayes pattern of the actual split product is jointly Borel:
unrealized patterns are empty, and realized ones are cylinder
rectangles assembled from the single-task equality rectangles. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

set_option maxHeartbeats 1250000 in
theorem NamedSplitIidRiskLaws.pattern_measurable {G : B} {S X σ τ tg tn xg xn : bSet B}
    {μ : NamedProbabilityCutReading G S σ tg tn} {ν : NamedProbabilityCutReading G X τ xg xn}
    {r : ℕ} {names : A4SectionRisk.ModelRiskCutNames B} (L : NamedSplitIidRiskLaws μ ν r names)
    (t : Θ → bSet B) (obs lab : bSet B)
    (hRead : HasNamedIidSplitPatternReadings G r (namedSplitCarrier r S X) L.d.obsGraph L.d.labelGraph
      (fun _ => bSet.prod S X) (fun _ => obs) (fun _ => lab) (fun _ => t))
    (A C : BayesPattern Θ → bSet B)
    (hA : ∀ p, G ≤ A p ∈ᴮ σ) (hC : ∀ p, G ≤ C p ∈ᴮ τ)
    (hFactor : ∀ p, G ≤ namedBayesPattern (bSet.prod S X) obs lab t p =ᴮ bSet.prod (A p) (C p))
    (q : BayesPattern (Fin r → Θ)) :
    G ≤ namedBayesPattern (bSet.prod L.d.training L.d.testing) L.d.obsGraph L.d.labelGraph
      (fun u => atomicTupleName r (fun i => t (u i))) q ∈ᴮ
        namedProductBorel L.d.training L.d.testing L.d.trainComplete L.d.testComplete := by
  let Z := namedSplitCarrier r S X
  let J := namedProductBorel L.d.training L.d.testing L.d.trainComplete L.d.testComplete
  let targets (u : Fin r → Θ) := atomicTupleName r (fun i => t (u i))
  let V := namedBayesPattern Z L.d.obsGraph L.d.labelGraph targets q
  have hZ : bSet.prod L.d.training L.d.testing = Z := congrArg₂ bSet.prod L.layout.1 L.layout.2
  change G ≤ namedBayesPattern (bSet.prod L.d.training L.d.testing) L.d.obsGraph L.d.labelGraph targets q ∈ᴮ J
  rw [hZ]
  by_cases h : ∃ p : Fin r → BayesPattern Θ, (∀ i, (p i).Valid) ∧ iidBayesPattern r p = q
  · obtain ⟨p,hValid,hq⟩ := h
    let a := A ∘ p
    let c := C ∘ p
    have hAs (i : Fin r) : G ≤ a i ⊆ᴮ S := sigmaEvent_subset μ.finite.sigma (hA _)
    have hCs (i : Fin r) : G ≤ c i ⊆ᴮ X := sigmaEvent_subset ν.finite.sigma (hC _)
    have hAevent : G ≤ namedIidCylinder r a ∈ᴮ L.d.trainComplete := by
      exact bSet.mem_of_mem_subset L.train_borel_in_completion
        (bSet.mem_congr (namedIidCylinderEvent_eq r S a hAs) bSet.bv_refl
          (namedIidCylinder_mem_namedIidCylinderSigma r (namedIidCarrier r S) σ a (fun i => hA _)))
    have hCevent : G ≤ namedIidCylinder r c ∈ᴮ L.d.testComplete := by
      exact bSet.mem_of_mem_subset L.test_borel_in_completion
        (bSet.mem_congr (namedIidCylinderEvent_eq r X c hCs) bSet.bv_refl
          (namedIidCylinder_mem_namedIidCylinderSigma r (namedIidCarrier r X) τ c (fun i => hC _)))
    have hRect : G ≤ bSet.prod (namedIidCylinder r a) (namedIidCylinder r c) ∈ᴮ J :=
      namedProductBorel_rectangle_measurable L.train.finite.sigma L.test.finite.sigma hAevent hCevent
    have hEq : G ≤ namedSplitPatternCylinder r Z (fun _ => bSet.prod S X) (fun _ => obs) (fun _ => lab)
        (fun _ => t) p =ᴮ bSet.prod (namedIidCylinder r a) (namedIidCylinder r c) :=
      bSet.bv_trans (namedSplitCylinder_congr r Z _ _ (fun i => hFactor (p i)))
        (namedSplitCylinder_rectangles r S X a c hAs hCs)
    have hCell := hRead.cylinder_eq_cell p hValid
    rw [hq] at hCell
    exact bSet.mem_congr (bSet.bv_trans (bSet.bv_symm hEq) hCell) bSet.bv_refl hRect
  · exact bSet.mem_congr (bSet.bv_symm (hRead.missing_eq_empty q h)) bSet.bv_refl L.joint.finite.empty_mem

#print axioms NamedSplitIidRiskLaws.pattern_measurable

end A4CH
