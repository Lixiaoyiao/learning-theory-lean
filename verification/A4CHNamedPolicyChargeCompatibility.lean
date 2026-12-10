import A4CHPolicyMinimax
import A4CHNamedMixtureCharges

/-! The actual finite-policy charges agree on equivalent label cells and
obey the joint budget on cells with conflicting labels. Pair budgets suffice
for strictly-above-half deterministic prediction. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {I : Type} [Fintype I]

def namedAgreementOn (obs lab U h k : bSet B) (conflict : Bool) : B :=
  ⨅ z : bSet B, (z ∈ᴮ U) ⟹
    (graphAgreementValue obs h k z ⊓
      (if conflict then (graphAgreementValue lab h k z)ᶜ else graphAgreementValue lab h k z))

theorem namedAgreementOn_at {Γ : B} {obs lab U h k x : bSet B} {conflict : Bool}
    (hA : Γ ≤ namedAgreementOn obs lab U h k conflict) (hx : Γ ≤ x ∈ᴮ U) :
    Γ ≤ graphAgreementValue obs h k x ⊓
      (if conflict then (graphAgreementValue lab h k x)ᶜ else graphAgreementValue lab h k x) :=
  (le_inf (hA.trans (iInf_le _ x)) hx).trans bv_imp_elim

def namedPolicyCharge (Z obs lab : bSet B) (t : I → bSet B) (w : RationalPrior (PatternPolicy I))
    (μ : bSet B → bSet B) (h : bSet B) : bSet B → bSet B :=
  namedMixtureCharge w μ (fun s => namedPolicySuccess Z obs lab t s h)

theorem namedPolicyCharge_agrees {Γ Δ : B} {Z σ obs lab : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) (w : RationalPrior (PatternPolicy I)) (t : I → bSet B)
    (U h k : bSet B) (hΔ : Δ ≤ Γ)
    (ho : Δ ≤ bSet.is_func obs) (hl : Δ ≤ bSet.is_func lab)
    (hA : Δ ≤ namedAgreementOn obs lab U h k false) :
    Δ ≤ namedPolicyCharge Z obs lab t w μ h U =ᴮ namedPolicyCharge Z obs lab t w μ k U := by
  unfold namedPolicyCharge namedMixtureCharge
  apply finiteWeightedCut_congr
  intro p
  have he : Δ ≤ namedEventIntersection U (namedPolicySuccess Z obs lab t p h) =ᴮ
      namedEventIntersection U (namedPolicySuccess Z obs lab t p k) := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedEventIntersection_mem,namedEventIntersection_mem,← inf_assoc,← inf_assoc]
    let G := Δ ⊓ (z ∈ᴮ U)
    have ha := namedAgreementOn_at (inf_le_left.trans hA) (inf_le_right : G ≤ z ∈ᴮ U)
    exact namedPolicySuccess_on_agreement Z obs lab t p h k z
      (inf_le_left.trans ho) (inf_le_left.trans hl) (ha.trans inf_le_left) (ha.trans inf_le_right)
  exact (le_inf hΔ he).trans (hμ.congr _ _)

set_option maxHeartbeats 1550000 in
theorem namedPolicyCharge_pair_budget {Γ Δ : B} {Z σ obs lab : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) (w : RationalPrior (PatternPolicy I)) (t : I → bSet B)
    (U h k : bSet B) (hΔ : Δ ≤ Γ) (hU : Δ ≤ U ∈ᴮ σ)
    (ho : Δ ≤ bSet.is_func obs) (hl : Δ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Δ Z obs t) (hL : NamedLookupsOn Δ Z lab t)
    (hEh : ∀ p, Δ ≤ namedPolicySuccess Z obs lab t p h ∈ᴮ σ)
    (hEk : ∀ p, Δ ≤ namedPolicySuccess Z obs lab t p k ∈ᴮ σ)
    (hA : Δ ≤ namedAgreementOn obs lab U h k true) :
    Δ ≤ addCut (namedPolicyCharge Z obs lab t w μ h U) (namedPolicyCharge Z obs lab t w μ k U) ⊆ᴮ μ U := by
  let V (p : PatternPolicy I) := namedEventIntersection U (namedPolicySuccess Z obs lab t p h)
  let W (p : PatternPolicy I) := namedEventIntersection U (namedPolicySuccess Z obs lab t p k)
  have hσ := hΔ.trans hμ.sigma
  have hV (p : PatternPolicy I) : Δ ≤ V p ∈ᴮ σ := namedEventIntersection_sigma hσ hU (hEh p)
  have hW (p : PatternPolicy I) : Δ ≤ W p ∈ᴮ σ := namedEventIntersection_sigma hσ hU (hEk p)
  have hVt (p : PatternPolicy I) : Δ ≤ μ (V p) ∈ᴮ roundedCutCarrier B :=
    (le_inf hΔ (hV p)).trans (hμ.typed _)
  have hWt (p : PatternPolicy I) : Δ ≤ μ (W p) ∈ᴮ roundedCutCarrier B :=
    (le_inf hΔ (hW p)).trans (hμ.typed _)
  have hpBudget (p : PatternPolicy I) : Δ ≤ addCut (μ (V p)) (μ (W p)) ⊆ᴮ μ U := by
    have hDis : Δ ≤ namedDisjointValue (V p) (W p) := by
      apply le_iInf
      intro z
      rw [← deduction]
      change Δ ⊓ ((z ∈ᴮ namedEventIntersection U (namedPolicySuccess Z obs lab t p h)) ⊓
        (z ∈ᴮ namedEventIntersection U (namedPolicySuccess Z obs lab t p k))) ≤ ⊥
      rw [namedEventIntersection_mem,namedEventIntersection_mem]
      let G := Δ ⊓ (z ∈ᴮ U)
      have hGu : G ≤ z ∈ᴮ U := inf_le_right
      have hGz : G ≤ z ∈ᴮ Z :=
        bSet.mem_of_mem_subset (inf_le_left.trans (sigmaEvent_subset hσ hU)) hGu
      obtain ⟨a,ha⟩ := hO z
      obtain ⟨y,hy⟩ := hL z
      have hLocal := namedAgreementOn_at (inf_le_left.trans hA) hGu
      have hBad := namedPolicySuccess_disjoint_on_separate Z obs lab t p h k z a y
        (inf_le_left.trans ho) (inf_le_left.trans hl)
        (fun i => (le_inf inf_le_left hGz).trans (ha i)) (fun i => (le_inf inf_le_left hGz).trans (hy i))
        (hLocal.trans inf_le_left) (hLocal.trans inf_le_right)
      exact (le_inf (le_inf (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_left)))
        (inf_le_right.trans (inf_le_left.trans inf_le_right))) (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans hBad
    have hs := (le_inf (le_inf hΔ (le_inf (hV p) (hW p))) hDis).trans (hμ.disjointAdd _ _)
    have hSub : Δ ≤ namedUnion₂ (V p) (W p) ⊆ᴮ U := by
      apply namedEvent_subset_of_mem
      intro z
      change Δ ⊓ (z ∈ᴮ namedUnion₂ (namedEventIntersection U _) (namedEventIntersection U _)) ≤ _
      rw [namedUnion₂_mem,namedEventIntersection_mem,namedEventIntersection_mem]
      exact inf_le_right.trans (sup_le inf_le_left inf_le_left)
    have ht := namedFiniteCutLaw_mono hμ hΔ (namedUnion₂_sigma hσ (hV p) (hW p)) hU hSub
    exact bSet.bv_rw'' (bSet.bv_symm hs) ht bSet.B_ext_subset_left
  have hMean : Δ ≤ finiteWeightedCut w.mass (fun p => addCut (μ (V p)) (μ (W p))) ⊆ᴮ μ U := by
    apply bSet.bv_rw'' (finiteWeightedCut_const w.mass (μ U) w.nonneg w.total ((le_inf hΔ hU).trans (hμ.typed _))) _
      bSet.B_ext_subset_right
    exact finiteWeightedCut_mono w.mass _ _ hpBudget
  exact bSet.bv_rw'' (finiteWeightedCut_add w.mass (fun p => μ (V p)) (fun p => μ (W p)) w.nonneg hVt hWt)
    hMean bSet.B_ext_subset_left

#print axioms namedPolicyCharge_agrees
#print axioms namedPolicyCharge_pair_budget

end A4CH
