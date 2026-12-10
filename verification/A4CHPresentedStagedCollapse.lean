import A4CHStagedCollapseSeparation
import A4CHNamedCountableSeparationCode
import A4CHCountableBorelPresentationFormula

/-! The CH refutation on the original named carriers, using internally
enumerated separating Borel generators and arbitrary named schedules. -/

open Fol Lattice A4BooleanReal A4Borel A4SectionRisk A4RiskSeries collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

private theorem collapse_scoreIndex_nonempty : Nonempty (OmegaScoreIndex 𝔹_collapse) := by
  have hω : ∃ z, z ∈ PSet.aleph_one := by
    simpa only [PSet.aleph_one,Nat.cast_one] using (PSet.card_ex_aleph_exists_mem (n := 1))
  obtain ⟨z,hz⟩ := hω
  rw [PSet.mem_unfold] at hz
  obtain ⟨i,_⟩ := hz
  exact ⟨bSet.check_cast_symm (x := PSet.aleph_one) i⟩

set_option maxHeartbeats 2700000 in
/-- The collapse comparison needs only countable separating presentations,
so there is no input or label recoding of the learning experiment. -/
theorem exists_collapse_presented_iid_staged_false {G : 𝔹_collapse}
    {X Y C E g h H graph nulls : CollapseBorelName}
    (law : NamedProbabilityCutGraph G X (generatedBorelName X C) graph nulls)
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
    (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ μ : NamedProbabilityCutReading G X (generatedBorelName X C) graph nulls,
      ∃ K : ∀ k : ℕ, NamedIidTrainingRiskLaws μ k (collapseSingleReadouts k X Y H template),
        ∃ L : ∀ k r : ℕ, NamedSplitIidRiskLaws (K k).train (K k).test r (collapseProductReadouts r (K k).d template),
          let single (k : ℕ) := atomicGridNames (K k).d
          let product (k r : ℕ) := atomicGridNames (L k r).d
          let d := namedIidStageCutRelations sampleGraph repeatGraph single product
          let S := namedIidSingleStageTable sampleGraph single
          let J := namedIidProductStageTable sampleGraph repeatGraph product
          G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
            (.cons d.margin (.cons S (.cons J (.cons d.order (.cons d.rationals (.cons d.positiveRationals .nil))))))
            stagedLearningFormula .nil)ᶜ := by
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
  have hXin : G ≤ ⨅ x : CollapseBorelName, (x ∈ᴮ X) ⟹ (({x} : CollapseBorelName) ∈ᴮ generatedBorelName X C) := by
    apply le_iInf
    intro x
    rw [← _root_.deduction]
    exact namedSingleton_measurable_of_countable_separation A
      (inf_le_left.trans law.sigma) (fun i => inf_le_left.trans (hA i))
      (fun y z => (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left))).trans (hSepX y z))
      inf_le_right
  obtain ⟨μ⟩ := law.exists_reading
  let K (k : ℕ) := Classical.choice (exists_namedIidTrainingRiskLaws μ
    (law.function.trans (inf_le_left.trans inf_le_left)) hXin k (collapseSingleReadouts k X Y H template))
  let L (k r : ℕ) := Classical.choice (exists_namedSplitIidRiskLaws (K k).train (K k).test
    ((K k).trainGraph.function.trans (inf_le_left.trans inf_le_left))
    ((K k).testGraph.function.trans (inf_le_left.trans inf_le_left)) r (collapseProductReadouts r (K k).d template))
  refine ⟨μ,K,L,?_⟩
  dsimp only
  rw [namedIidStagedLearningFormula_eq_learningCutFormula sampleGraph repeatGraph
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

#print axioms exists_collapse_presented_iid_staged_false
end A4CH
