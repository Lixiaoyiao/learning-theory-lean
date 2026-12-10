import A4NamedCirclePrefixAdmissibility
import A4NamedCircleTargetPartition

/-! Full admissibility of the shared-prefix rule on arbitrary named
targets, including target tuples whose types vary by condition. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open A4SectionRisk Fol Lattice
open scoped bSet Flypitch Cardinal Classical

noncomputable section

namespace A4MarkedCircle

private abbrev I := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra I
private abbrev Name := RandomRationalName I

private def admissibilityArgs (d : ModelRiskCutNames B) (rule t : Name) : DVec Name 13 :=
  DVec.cons rule (DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier
    (DVec.cons d.labelCarrier (DVec.cons t (DVec.cons d.training (DVec.cons d.testing
      (DVec.cons d.trainComplete (DVec.cons d.testMeasure (DVec.cons d.rationals
        (DVec.cons d.reals (DVec.cons d.realRatLess DVec.nil))))))))))))

private theorem admissibilityArgs_realize (d : ModelRiskCutNames B) (rule t : Name) :
    boolean_realize_bounded_formula (S := V B) (admissibilityArgs d rule t) probabilityAdmissibilityFormula DVec.nil =
      probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
        d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess :=
  probabilityAdmissibilityFormula_realize _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 1400000 in
private theorem prefixSublevels_ext_target (d : ModelRiskCutNames B) (rule : Name) :
    bSet.B_ext (fun t => probabilityAdmissibilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier
      t d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess) := by
  intro x y
  dsimp only
  rw [← admissibilityArgs_realize,← admissibilityArgs_realize]
  have hVec : (x =ᴮ y) ≤ ⨅ j : Fin 13, (V B).eq
      ((admissibilityArgs d rule x).nth j.val j.isLt) ((admissibilityArgs d rule y).nth j.val j.isLt) := by
    apply le_iInf
    intro j
    fin_cases j <;> first | exact le_rfl | exact bSet.bv_refl
  exact (inf_le_inf_right _ hVec).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ probabilityAdmissibilityFormula DVec.nil)

set_option maxHeartbeats 1600000 in
theorem markedCirclePrefixLearnerGraph_admissible (T : Name) (r n : ℕ)
    (hT : (⊤ : B) ≤ T ⊆ᴮ circleParamSpace I) :
    (⊤ : B) ≤ (markedCircleProductRiskNames T r n).admissible
      (markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r n) := by
  let d := markedCircleProductRiskNames T r n
  let rule := markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r n
  refine le_inf (markedCirclePrefixLearnerGraph_ruleValue T smallLebesgueCutPrefixRelation r n) (le_iInf fun t => ?_)
  rw [← _root_.deduction,top_inf_eq]
  let Γ := (t ∈ᴮ d.targets)
  have ht : Γ ≤ t ∈ᴮ circleTupleCarrier (markedCircleTargetCarrier T) r := le_rfl
  refine le_inf (markedCirclePrefixLearnerGraph_sectionAdmissible T smallLebesgueCutPrefixRelation r n t hT ht) ?_
  obtain ⟨point,guard,hPoint,hCover,_,hBranch⟩ := markedCircleProduct_target_kind_partition T r t hT ht
  choose p hp hNames using fun i => exists_circleParamReading (hPoint i)
  refine hCover.le.trans (iSup_le fun kind => ?_)
  obtain ⟨hGuard,hTuple,hConst⟩ := hBranch kind
  let row (i : Fin r) := circleTargetName (kind i) (namedCircleParam (p i) (hp i))
  let original (i : Fin r) := circleTargetName (kind i) (point i)
  let fixed := circleTupleName r row
  have hRows (i : Fin r) : guard kind ≤ original i =ᴮ row i :=
    circleTargetName_congr _ (hGuard.trans (hNames i))
  have hFixed : guard kind ≤ t =ᴮ fixed :=
    bSet.bv_trans hTuple (circleTupleName_congr r original row hRows)
  have hRow (i : Fin r) : guard kind ≤ row i ∈ᴮ markedCircleTargetCarrier T := by
    refine bSet.mem_congr (hRows i) bSet.bv_refl ?_
    cases hk : kind i
    · have h := translationTarget_mem T (point i) (hGuard.trans (hPoint i))
      simpa only [original,circleTargetName,hk,Bool.false_eq_true,if_false] using h
    · have h := constantTarget_mem T (point i) (hConst i hk)
      simpa only [original,circleTargetName,hk,if_true] using h
  have h := prefixProbability_sublevels T kind p hp hT hRow (n := n)
  exact (le_inf (bSet.bv_symm hFixed) h).trans (prefixSublevels_ext_target d rule fixed t)

#print axioms markedCirclePrefixLearnerGraph_admissible

end A4MarkedCircle
