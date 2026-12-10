import A4CHScoreChargeTotal
import A4CHGlobalCompatibleCharges
import A4CHNamedScorePairFailure

/-! From actual finite-prior Bayes cuts to one named ω₁ table of coherent
strict-majority tests, with the quantitative bound on failures. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev OmegaScoreIndex (B : Type) [NontrivialCompleteBooleanAlgebra B] := (omegaOne : bSet B).type

def namedAgreementCell (Z obs lab h k : bSet B) (conflict : Bool) : bSet B :=
  namedEventIntersection (graphAgreementEvent Z obs h k)
    (if conflict then namedRelativeComplement Z (graphAgreementEvent Z lab h k)
      else graphAgreementEvent Z lab h k)

theorem namedAgreementCell_sigma {Γ : B} {Z σ obs lab h k : bSet B} (conflict : Bool)
    (hS : Γ ≤ sigmaFamilyValue Z σ) (hO : Γ ≤ graphAgreementEvent Z obs h k ∈ᴮ σ)
    (hL : Γ ≤ graphAgreementEvent Z lab h k ∈ᴮ σ) :
    Γ ≤ namedAgreementCell Z obs lab h k conflict ∈ᴮ σ := by
  apply namedEventIntersection_sigma hS hO
  cases conflict
  · exact hL
  · exact namedRelativeComplement_sigma hS hL

theorem namedAgreementOn_of_subset_cell {Γ : B} {Z U obs lab h k : bSet B} {conflict : Bool}
    (hU : Γ ≤ U ⊆ᴮ namedAgreementCell Z obs lab h k conflict) :
    Γ ≤ namedAgreementOn obs lab U h k conflict := by
  apply le_iInf
  intro z
  rw [← deduction]
  let Δ := Γ ⊓ (z ∈ᴮ U)
  have hz : Δ ≤ z ∈ᴮ namedAgreementCell Z obs lab h k conflict :=
    bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
  change Δ ≤ _
  have hA := hz.trans_eq (namedEventIntersection_mem ..)
  have hO := (hA.trans inf_le_left).trans_eq (graphAgreementEvent_mem Z obs h k z)
  refine le_inf (hO.trans inf_le_right) ?_
  cases conflict with
  | false =>
    exact ((hA.trans inf_le_right).trans_eq (graphAgreementEvent_mem Z lab h k z)).trans inf_le_right
  | true =>
    change Δ ≤ (graphAgreementValue lab h k z)ᶜ
    have hN : Δ ≤ ((z ∈ᴮ Z) ⊓ graphAgreementValue lab h k z)ᶜ := by
      have hn : Δ ≤ z ∈ᴮ namedRelativeComplement Z (graphAgreementEvent Z lab h k) := hA.trans inf_le_right
      rw [namedRelativeComplement_mem,graphAgreementEvent_mem] at hn
      exact hn.trans inf_le_right
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    exact (le_inf (le_inf (inf_le_left.trans (hO.trans inf_le_left)) inf_le_right)
      (inf_le_left.trans hN)).trans inf_compl_eq_bot.le

structure NamedBayesScorePackage {Γ : B} {Z σ graph nulls : bSet B}
    (L : NamedProbabilityCutReading Γ Z σ graph nulls) (obs lab : bSet B)
    (t : OmegaScoreIndex B → bSet B) (a : ℚ) where
  charge : OmegaScoreIndex B → bSet B → bSet B
  score : NamedOmegaStrictScores Γ Z σ charge L.mass (1/2)
  failure : ∀ i, Γ ≤ L.mass (namedRelativeComplement Z (score.layers i).support) ⊆ᴮ checkedCut (2*(1-a))
  pairNull : ∀ i j, Γ ≤ namedScorePairFailure
    (namedAgreementCell Z obs lab (t i) (t j) false) (namedAgreementCell Z obs lab (t i) (t j) true)
      (score.layers i).support (score.layers j).support ∈ᴮ nulls

set_option maxHeartbeats 1800000 in
theorem exists_namedBayesScorePackage [Nonempty (OmegaScoreIndex B)]
    {Γ : B} {Z σ graph nulls obs lab : bSet B} (L : NamedProbabilityCutReading Γ Z σ graph nulls)
    (t : OmegaScoreIndex B → bSet B)
    (hZ : Γ ≤ Z ∈ᴮ σ) (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Γ Z obs t) (hL : NamedLookupsOn Γ Z lab t)
    (hObs : ∀ i j, Γ ≤ graphAgreementEvent Z obs (t i) (t j) ∈ᴮ σ)
    (hLab : ∀ i j, Γ ≤ graphAgreementEvent Z lab (t i) (t j) ∈ᴮ σ)
    {a c : ℚ} (ha : 0 ≤ a ∧ a ≤ 1) (hac : a < c)
    (hPrior : ∀ (n : ℕ) (f : Fin (n+1) → OmegaScoreIndex B) (π : RationalPrior (Fin (n+1))),
      Γ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation Z obs lab (fun i => t (f i)) L.mass π) :
    Nonempty (NamedBayesScorePackage L obs lab t a) := by
  obtain ⟨ν,hν⟩ := exists_compatible_score_family_of_namedBayes L.finite t ho hl hO hL hObs hLab ha hac hPrior
  let charge := totalScoreCharge L.finite.empty_mem ν
  have hFinite (i : OmegaScoreIndex B) : NamedFiniteCutLaw Γ Z σ (charge i) := totalScoreCharge_finite L.finite hν i
  have hCount (i : OmegaScoreIndex B) : NamedCountablyAdditiveCutCharge Γ σ (charge i) :=
    totalScoreCharge_countable L.finite L.countable hν i
  have hDom (i : OmegaScoreIndex B) (U : bSet B) : Γ ⊓ (U ∈ᴮ σ) ≤ charge i U ⊆ᴮ L.mass U :=
    totalScoreCharge_dominated L.finite hν i U
  obtain ⟨H⟩ := exists_namedOmegaStrictScores charge L.mass (1/2)
    L.finite.sigma hCount L.countable (by norm_num) (by norm_num)
  refine ⟨⟨charge,H,?_,?_⟩⟩
  · intro i
    have h := (H.layers i).failure_mass_le L.finite.sigma (hFinite i).toNamedBoundedCutCharge
      L.finite.toNamedBoundedCutCharge (by norm_num) (by norm_num) (hDom i) L.one
      (totalScoreCharge_total L.finite hν hZ i)
    have he : (1-a)/(1-(1/2:ℚ)) = 2*(1-a) := by ring
    rw [he] at h
    exact h
  · intro i j
    let EQ := namedAgreementCell Z obs lab (t i) (t j) false
    let NE := namedAgreementCell Z obs lab (t i) (t j) true
    have hEQ : Γ ≤ EQ ∈ᴮ σ := namedAgreementCell_sigma false L.finite.sigma (hObs i j) (hLab i j)
    have hNE : Γ ≤ NE ∈ᴮ σ := namedAgreementCell_sigma true L.finite.sigma (hObs i j) (hLab i j)
    exact (namedScorePairFailure_null L (H.layers i) (H.layers j)
      (hFinite i).toNamedBoundedCutCharge (hFinite j).toNamedBoundedCutCharge
      (by norm_num) (by norm_num) hEQ hNE
      (fun U hU hSub => totalScoreCharge_agree L.finite hν i j U hU (namedAgreementOn_of_subset_cell hSub))
      (fun U hU hSub => totalScoreCharge_budget L.finite hν i j U hU (namedAgreementOn_of_subset_cell hSub))).2

#print axioms exists_namedBayesScorePackage

end A4CH
