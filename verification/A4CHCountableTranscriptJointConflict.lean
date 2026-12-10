import A4CHCountableTranscriptJointRows
import A4CHAtomicBayesBranch
import A4CHNamedStrictProbabilityLaw
import A4CHAtomicFiberPackage

/-! Same observed transcript and distinct majority labels on the
joint carrier are covered by the actual Bayes pair error. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedTranscriptConflict_subset {Γ D : B} (d : ModelRiskCutNames B)
    {σ graph nulls : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    {ρ : NamedProbabilityCutReading Γ (transcriptJoint d) σ graph nulls}
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (a : bSet B) (i j : OmegaScoreIndex B)
    (hLab : D ≤ bSet.is_func d.labelGraph) :
    let H (i : OmegaScoreIndex B) := (P.score.layers i).support
    let R := namedTranscriptHighGraph d t H a
    let L := namedTranscriptLabelGraph d t
    D ≤ namedRelationSection (transcriptJoint d) (namedAtomicCompatibilityError (transcriptJoint d) omegaOne R L ((omegaOne : bSet B).func i)) ((omegaOne : bSet B).func j) ⊆ᴮ
      namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j := by
  let H (i : OmegaScoreIndex B) := (P.score.layers i).support
  let R := namedTranscriptHighGraph d t H a
  let L := namedTranscriptLabelGraph d t
  let Bad := namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j
  apply namedEvent_subset_of_mem
  intro x
  simp only [namedRelationSection_mem,namedAtomicCompatibilityError_pair]
  simp only [inf_iSup_eq']
  apply iSup_le
  intro y
  apply iSup_le
  intro z
  let A (k : OmegaScoreIndex B) := bSet.pair ((omegaOne : bSet B).func k) x ∈ᴮ R
  let C (k : OmegaScoreIndex B) (v : bSet B) := bSet.pair (bSet.pair ((omegaOne : bSet B).func k) x) v ∈ᴮ L
  let Δ := D ⊓ ((x ∈ᴮ (transcriptJoint d)) ⊓
    ((((omegaOne : bSet B).func j ∈ᴮ omegaOne) ⊓ (x ∈ᴮ (transcriptJoint d))) ⊓ ((A i ⊓ A j) ⊓ ((C i y ⊓ C j z) ⊓ (y =ᴮ z)ᶜ))))
  change Δ ≤ _
  have hΓ : Δ ≤ D := inf_le_left
  have hx : Δ ≤ x ∈ᴮ (transcriptJoint d) := inf_le_right.trans inf_le_left
  have hHigh (k : OmegaScoreIndex B) (hk : Δ ≤ A k) :
      Δ ≤ (x ∈ᴮ H k) ⊓ transcriptFibreObs d (t k) x a :=
    (hk.trans_eq (namedTranscriptHighGraph_lookup d t H a x k)).trans inf_le_right
  have hD : Δ ≤ ((A i ⊓ A j) ⊓ ((C i y ⊓ C j z) ⊓ (y =ᴮ z)ᶜ)) :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hHi := hHigh i (hD.trans (inf_le_left.trans inf_le_left))
  have hHj := hHigh j (hD.trans (inf_le_left.trans inf_le_right))
  have hRy : Δ ≤ transcriptFibreLabel d (t i) x y :=
    ((hD.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans_eq
      (namedTranscriptLabelGraph_lookup d t x y i)).trans inf_le_right
  have hRz : Δ ≤ transcriptFibreLabel d (t j) x z :=
    ((hD.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans_eq
      (namedTranscriptLabelGraph_lookup d t x z j)).trans inf_le_right
  have hO : Δ ≤ graphAgreementValue d.obsGraph (t i) (t j) (x) :=
    le_iSup_of_le a (le_inf (hHi.trans inf_le_right) (hHj.trans inf_le_right))
  have hNC : Δ ≤ (graphAgreementValue d.labelGraph (t i) (t j) (x))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hEq := graphAgreementValue_eq_second_lookup (k := t j) (hΓ.trans hLab) hRy
    rw [hEq]
    have hDiff : Δ ⊓ transcriptFibreLabel d (t j) x y ≤ y =ᴮ z :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans (hΓ.trans hLab)) bSet.bv_refl inf_le_right (inf_le_left.trans hRz)
    exact (le_inf hDiff (inf_le_left.trans (hD.trans (inf_le_right.trans inf_le_right)))).trans_eq inf_compl_eq_bot
  have hCell : Δ ≤ x ∈ᴮ namedModelScorePairCell (transcriptJoint d) d.obsGraph d.labelGraph (t i) (t j) true := by
    simp only [namedModelScorePairCell_mem,if_true]
    exact le_inf hx (le_inf hO hNC)
  have hb : Δ ≤ x ∈ᴮ Bad := by
    unfold Bad namedOmegaScoreBadRows
    rw [namedScorePairFailure_mem]
    exact (le_inf hCell (le_inf (hHi.trans inf_le_left) (hHj.trans inf_le_left))).trans le_sup_right
  exact hb

theorem namedTranscriptConflict_null {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    {ρ : NamedProbabilityCutReading Γ (transcriptJoint d) σ graph nulls}
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (a : bSet B) (hLab : Γ ≤ bSet.is_func d.labelGraph) (hIdeal : Γ ≤ sigmaIdealClosureValue nulls) :
    let H (i : OmegaScoreIndex B) := (P.score.layers i).support
    let R := namedTranscriptHighGraph d t H a
    let L := namedTranscriptLabelGraph d t
    Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection (transcriptJoint d)
        (namedAtomicCompatibilityError (transcriptJoint d) omegaOne R L i) j ∈ᴮ nulls) := by
  apply namedAtomicConflict_all_of_checked
  intro i j
  let F := namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j
  have hF : Γ ≤ F ∈ᴮ nulls := P.pairNull i j
  have hSub := namedTranscriptConflict_subset d P a i j hLab
  exact (le_inf (((hIdeal.trans inf_le_left).trans (iInf_le _ F)).trans (iInf_le _ _))
    (le_inf hF hSub)).trans bv_imp_elim

#print axioms namedTranscriptConflict_null
end A4CH
