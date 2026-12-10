import A4NamedCircleProductUpperGood
import A4NamedCirclePrefixAdmissibleRule

/-! The named prefix learner attains the dyadic product-risk bound. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open A4RationalCovers A4SectionRisk A4Probability
open MeasureTheory Lattice
open scoped bSet Flypitch Cardinal Classical

noncomputable section

namespace A4MarkedCircle

private abbrev I := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra I
private abbrev Name := RandomRationalName I

set_option maxHeartbeats 2400000 in
theorem markedCirclePrefixLearner_productRisk_upper_of_admissible {Γ : B} (n : ℕ)
    (hAdm : Γ ≤ (markedCircleProductRiskNames smallLebesgueCutFamily (n+1) (n+1)).admissible
      (markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation (n+1) (n+1))) :
    Γ ≤ riskUpperValue (markedCircleProductRiskNames smallLebesgueCutFamily (n+1) (n+1))
      (rationalNameTag (2 * prefixProductMassBound n)) := by
  let T := smallLebesgueCutFamily
  let r := n+1
  let d := markedCircleProductRiskNames T r (n+1)
  let rule := markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r (n+1)
  let q := prefixProductMassBound n
  have hq : 0 < q := by
    unfold q prefixProductMassBound isolatedCircleMass
    positivity
  refine markedCircleProduct_riskUpper_of_allMeshes T r (n+1) rule q (2*q) (by linarith) hAdm (fun t => ?_)
  let Δ := Γ ⊓ (t ∈ᴮ d.targets)
  have ht : Δ ≤ t ∈ᴮ circleTupleCarrier (markedCircleTargetCarrier T) r := inf_le_right
  obtain ⟨point,condition,hPoint,hCover,_,hKind⟩ := markedCircleProduct_target_kind_partition T r t
    smallLebesgueCutFamily_subset_circleParamSpace ht
  refine hCover.le.trans (iSup_le fun kind => ?_)
  obtain ⟨hΔ,hEq,hConst⟩ := hKind kind
  obtain ⟨rankCondition,hRankCover,hRank⟩ := markedCircleProduct_target_rank_partition kind point hConst
  refine hRankCover.le.trans (iSup_le fun idx => ?_)
  obtain ⟨hKindCond,hIndex⟩ := hRank idx
  let Ξ := rankCondition idx
  have hPoint' (i : Fin r) : Ξ ≤ point i ∈ᴮ circleParamSpace I := (hKindCond.trans hΔ).trans (hPoint i)
  have chooseMaximum :
      ∃ largest : Fin r, (∀ i, kind i = true → smallLebesgueCutRank (idx i) ≤ smallLebesgueCutRank (idx largest)) ∧
        (kind largest = true ∨ ∀ i, kind i = false) := by
    by_cases h : ∃ i, kind i = true
    · obtain ⟨i,hi,hmax⟩ := markedCircleProduct_largest_constant kind idx h
      exact ⟨i,hmax,Or.inl hi⟩
    · have hn (i : Fin r) : kind i = false := by
        cases hi : kind i
        · rfl
        · exact (h ⟨i,hi⟩).elim
      exact ⟨(0 : Fin (n+1)),fun i hi => (h ⟨i,hi⟩).elim,Or.inr hn⟩
  obtain ⟨largest,hMax,hCase⟩ := chooseMaximum
  let bad := markedCircleBadTrainingEvent I n largest
  let excluded := namedFamilyUnion (prefixTrainException (n := n) (idx largest) point)
  let pBad := measurableRationalCutName (fun _ : I → ℕ → Bool =>
    (productTrainLaw dyadicWeights r n).real (markedCircleBadTrainingSet n largest)) measurable_const
  exact markedCircleProduct_allMeshes_of_probabilityOne T r (n+1) rule t bad excluded pBad q
    (le_top.trans (markedCircleBadTrainingEvent_probability n largest))
    (prefixTrainException_union_mem_nullFamily (idx largest) point hPoint')
    (le_top.trans (markedCircleBadTrainingEvent_cut_le n largest))
    (markedCirclePrefixLearner_goodScore_on_target_partition r n kind point idx largest t
      (hKindCond.trans hEq) hPoint' hIndex hMax hCase)

theorem markedCirclePrefixLearner_productRisk_upper (n : ℕ) :
    (⊤ : B) ≤ riskUpperValue (markedCircleProductRiskNames smallLebesgueCutFamily (n+1) (n+1))
      (rationalNameTag (2 * prefixProductMassBound n)) :=
  markedCirclePrefixLearner_productRisk_upper_of_admissible n
    (markedCirclePrefixLearnerGraph_admissible smallLebesgueCutFamily (n+1) (n+1)
      smallLebesgueCutFamily_subset_circleParamSpace)

#print axioms markedCirclePrefixLearner_productRisk_upper_of_admissible
#print axioms markedCirclePrefixLearner_productRisk_upper

end A4MarkedCircle
