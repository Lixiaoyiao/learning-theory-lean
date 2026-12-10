import A4CHNamedBorelNullIdeal
import A4CHBayesPrefixGoodHigh

/-! The joint Bayes prefix exception is itself Borel and has mass
zero. The ambient outer null ideal need not consist of Borel sets. -/

open Lattice A4Borel A4CodedNull A4BooleanReal A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedOmegaScoreTable_prefix_BorelZero {Γ : B} {Z σ graph nulls i : bSet B}
    (ρ : NamedProbabilityCutReading Γ Z σ graph nulls) (row : OmegaScoreIndex B → bSet B)
    (hi : Γ ≤ i ∈ᴮ (omegaOne : bSet B))
    (hRow : ∀ j, Γ ≤ row j ∈ᴮ σ)
    (h0 : ∀ j, Γ ≤ ρ.mass (row j) =ᴮ checkedCut 0) :
    let V := namedBadUnion Z i (namedOmegaScoreTable row)
    (Γ ≤ V ∈ᴮ σ) ∧ (Γ ≤ ρ.mass V =ᴮ checkedCut 0) := by
  let V := namedBadUnion Z i (namedOmegaScoreTable row)
  have hOrd : Γ ≤ bSet.Ord (omegaOne : bSet B) := bSet.check_Ord PSet.aleph_one_Ord
  have hSub : Γ ≤ i ⊆ᴮ (omegaOne : bSet B) :=
    (le_inf ((hOrd.trans inf_le_right).trans (iInf_le _ i)) hi).trans bv_imp_elim
  have hV : Γ ≤ V ∈ᴮ σ := by
    apply namedSectionUnion_sigma ρ.finite.sigma (bSet.injects_into_omega_of_mem_aleph_one_check hi)
    apply le_iInf
    intro j
    rw [← deduction]
    let D := Γ ⊓ (j ∈ᴮ i)
    have hJ : D ≤ j ∈ᴮ (omegaOne : bSet B) := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
    rw [omegaOne_checkedIndex_cover] at hJ
    refine (le_inf le_rfl hJ).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro k
    let K := D ⊓ (j =ᴮ (omegaOne : bSet B).func k)
    let E := namedRelationSection Z (namedOmegaScoreTable row) j
    have he : K ≤ E =ᴮ row k := by
      apply namedSet_eq_of_pointwise_iff
      intro z
      rw [namedRelationSection_mem,← inf_assoc]
      have hl := namedOmegaScoreTable_lookup_on row j k z (show K ≤ j =ᴮ (omegaOne : bSet B).func k from inf_le_right)
      have hz : K ⊓ (z ∈ᴮ row k) ≤ z ∈ᴮ Z := bSet.mem_of_mem_subset
        (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (sigmaEvent_subset ρ.finite.sigma (hRow k))))) inf_le_right
      apply le_antisymm
      · apply le_inf (inf_le_left.trans inf_le_left)
        exact ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans_eq hl).trans inf_le_right
      · refine le_inf (le_inf inf_le_left hz) ?_
        exact hl.ge.trans inf_le_right
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (inf_le_left.trans (inf_le_left.trans (hRow k)))
  have hOuter : Γ ≤ V ∈ᴮ namedBorelOuterNull Z σ ρ.mass :=
    namedOmegaScoreTable_prefix_null row hi (namedBorelOuterNull_sigmaIdeal ρ) (namedBorelOuterNull_empty ρ)
      (fun j => namedBorelOuterNull_enter ρ le_rfl (hRow j) (h0 j) bSet.subset_self)
  exact ⟨hV,(namedBorelOuterNull_borel_eq_zero_iff ρ le_rfl hV).mp hOuter⟩

theorem namedBayesPairFailure_BorelZero {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls : bSet B} {a : ℚ} {t : OmegaScoreIndex B → bSet B}
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls)
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a)
    (hObs : ∀ i j, Γ ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.obsGraph (t i) (t j) ∈ᴮ σ)
    (hLab : ∀ i j, Γ ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.labelGraph (t i) (t j) ∈ᴮ σ)
    (i j : OmegaScoreIndex B) :
    let A := namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j
    (Γ ≤ A ∈ᴮ σ) ∧ (Γ ≤ ρ.mass A =ᴮ checkedCut 0) := by
  let Z := bSet.prod d.training d.testing
  let eq := namedModelScorePairCell Z d.obsGraph d.labelGraph (t i) (t j) false
  let ne := namedModelScorePairCell Z d.obsGraph d.labelGraph (t i) (t j) true
  let H := (P.score.layers i).support
  let K := (P.score.layers j).support
  let S := ρ.finite.sigma
  have heq := namedModelScorePairCell_sigma false S (hObs i j) (hLab i j)
  have hne := namedModelScorePairCell_sigma true S (hObs i j) (hLab i j)
  have hH : Γ ≤ H ∈ᴮ σ := (P.score.layers i).support_measurable S
  have hK : Γ ≤ K ∈ᴮ σ := (P.score.layers j).support_measurable S
  have hA : Γ ≤ namedScorePairFailure eq ne H K ∈ᴮ σ := by
    unfold namedScorePairFailure
    exact namedUnion₂_sigma S (namedUnion₂_sigma S
      (namedEventIntersection_sigma S heq (namedEventDifference_sigma S hH hK))
      (namedEventIntersection_sigma S heq (namedEventDifference_sigma S hK hH)))
      (namedEventIntersection_sigma S hne (namedEventIntersection_sigma S hH hK))
  exact ⟨hA,(le_inf (le_inf le_rfl hA) (P.pairNull i j)).trans (le_bihimp_iff.mp (ρ.null_iff _)).1⟩

theorem namedBayesPrefixBad_BorelZero {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls : bSet B} {a : ℚ} {t : OmegaScoreIndex B → bSet B}
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls)
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a)
    (hObs : ∀ i j, Γ ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.obsGraph (t i) (t j) ∈ᴮ σ)
    (hLab : ∀ i j, Γ ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.labelGraph (t i) (t j) ∈ᴮ σ)
    (i : OmegaScoreIndex B) :
    (Γ ≤ namedBayesPrefixBad P i ∈ᴮ σ) ∧ (Γ ≤ ρ.mass (namedBayesPrefixBad P i) =ᴮ checkedCut 0) := by
  have hi : Γ ≤ (omegaOne : bSet B).func i ∈ᴮ omegaOne := by
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  exact namedOmegaScoreTable_prefix_BorelZero ρ _ hi
    (fun j => (namedBayesPairFailure_BorelZero d ρ P hObs hLab i j).1)
    (fun j => (namedBayesPairFailure_BorelZero d ρ P hObs hLab i j).2)

#print axioms namedBayesPrefixBad_BorelZero

end A4CH
