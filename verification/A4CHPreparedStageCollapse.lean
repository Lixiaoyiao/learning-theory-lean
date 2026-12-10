import A4StagedLearningArithmeticModels

/-! Use prepared genuine single and repeated probability laws in the
CH comparison. The laws need not be selected by the existential proof. -/

open Fol Lattice A4BooleanReal A4Borel A4SectionRisk A4RiskSeries collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private collapse_scoreIndex_nonempty from A4CHPresentedStagedCollapse

set_option maxHeartbeats 2600000 in
theorem collapse_preparedStageGraphs_false {G : 𝔹_collapse}
    {X Y C E g h H graph nulls : CollapseBorelName}
    (μ : NamedProbabilityCutReading G X (generatedBorelName X C) graph nulls)
    (hX : G ≤ boolean_realize_bounded_formula (S := V 𝔹_collapse)
      (.cons (generatedBorelName X C) (.cons X (.cons C (.cons g .nil)))) countableBorelPresentationFormula .nil)
    (hY : G ≤ boolean_realize_bounded_formula (S := V 𝔹_collapse)
      (.cons (generatedBorelName Y E) (.cons Y (.cons E (.cons h .nil)))) countableBorelPresentationFormula .nil)
    (hH : G ≤ boolean_realize_bounded_formula (S := V 𝔹_collapse)
      (.cons H (.cons X (.cons Y (.cons (generatedBorelName X C) (.cons (generatedBorelName Y E) .nil)))))
      borelConceptClassFormula .nil)
    (sampleGraph repeatGraph : CollapseBorelName)
    (hSchedules : G ≤ boolean_realize_bounded_formula (S := V 𝔹_collapse)
      (.cons sampleGraph (.cons repeatGraph .nil)) iidScheduleFormula .nil)
    (template : ModelRiskCutNames 𝔹_collapse)
    (K : ∀ k : ℕ, NamedIidTrainingRiskLaws μ k (collapseSingleReadouts k X Y H template))
    (L : ∀ k r : ℕ, NamedSplitIidRiskLaws (K k).train (K k).test r (collapseProductReadouts r (K k).d template)) :
    let single (k : ℕ) := atomicGridNames (K k).d
    let product (k r : ℕ) := atomicGridNames (L k r).d
    let S := namedIidSingleStageTable sampleGraph single
    let J := namedIidProductStageTable sampleGraph repeatGraph product
    G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
      (.cons repeatGraph (.cons S (.cons J .nil))) stagedLearningWithRepeat .nil)ᶜ := by
  letI := collapse_scoreIndex_nonempty
  have hx := hX.trans_eq (countableBorelPresentationFormula_realize _ _ _ _)
  have hy := hY.trans_eq (countableBorelPresentationFormula_realize _ _ _ _)
  have hg : G ≤ bSet.is_function bSet.omega (bSet.bv_powerset X) g := hx.trans (inf_le_left.trans inf_le_left)
  have hh : G ≤ bSet.is_function bSet.omega (bSet.bv_powerset Y) h := hy.trans (inf_le_left.trans inf_le_left)
  have hCg := generatorRange_image_subset hg (hx.trans (inf_le_left.trans inf_le_right))
  have hEh := generatorRange_image_subset hh (hy.trans (inf_le_left.trans inf_le_right))
  obtain ⟨A,hA,hSepX⟩ := exists_generator_readings hg (hx.trans (inf_le_left.trans inf_le_right))
    (hx.trans (inf_le_right.trans inf_le_right))
  obtain ⟨C',hC',hSepY⟩ := exists_generator_readings hh (hy.trans (inf_le_left.trans inf_le_right))
    (hy.trans (inf_le_right.trans inf_le_right))
  have hClass := hH.trans_eq (borelConceptClassFormula_realize _ _ _ _ _)
  have hSub : G ≤ H ⊆ᴮ namedBorelConcepts X Y C E := by
    apply namedEvent_subset_of_mem
    intro f
    rw [namedBorelConcepts_mem_function]
    exact (le_inf (inf_le_left.trans (hClass.trans (inf_le_right.trans (iInf_le _ f)))) inf_le_right).trans bv_imp_elim
  have hNonempty := hClass.trans inf_le_left
  have hs := hSchedules.trans_eq (iidScheduleFormula_realize _ _)
  have hSample : G ≤ bSet.is_func' bSet.omega bSet.omega sampleGraph :=
    hs.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have hRepeat : G ≤ bSet.is_func' bSet.omega bSet.omega repeatGraph :=
    hs.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))
  have hPos (n : ℕ) : G ≤ (namedIidCountBand repeatGraph n 0)ᶜ :=
    (le_inf (hs.trans (inf_le_right.trans (iInf_le _ (bSet.of_nat n)))) bSet.of_nat_mem_omega).trans bv_imp_elim
  dsimp only
  rw [stagedLearningWithRepeat_namedIid, namedIidStagedLearningFormula_eq_learningCutFormula sampleGraph repeatGraph
    (fun k => atomicGridNames (K k).d) (fun k r => atomicGridNames (L k r).d)]
  apply booleanNamedSampleRepeatLearningFormula_false sampleGraph repeatGraph hSample hRepeat
    (fun k r u => riskUpperValue (atomicGridNames (L k r).d) (rationalTag u))
    (fun k l => riskLowerValue (atomicGridNames (K k).d) (rationalTag l)) (1/8) (by norm_num)
  intro n k r u l cut
  by_cases hr : 0 < r
  · exact (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right)) inf_le_right).trans
      (collapse_countably_presented_iid_no_gap (namedCountableSeparation_real_coded A hSepX)
        (hg.trans inf_le_left) (hh.trans inf_le_left) hCg hEh C' hC' hSepY hSub hNonempty
        k r hr template (K k) (L k r) u l cut)
  · have r0 : r = 0 := by omega
    subst r
    exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (hPos n))))).trans inf_compl_eq_bot.le

#print axioms collapse_preparedStageGraphs_false
end A4CH
