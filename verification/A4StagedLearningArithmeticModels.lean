import A4RiskSeriesRepeatArithmetic
import A4StagedRandomSeparation
import A4CHFixedMarginalExperimentFormula

/-! The same three-argument learning formula has opposite evaluations
on the genuine random and collapse experiments, with its outer
arithmetic defined inside the formula. -/

open Fol A4BooleanReal A4Borel A4LearningCuts A4SectionRisk LeanPapers.DirectSums.Risk
open A4RationalCovers collapse_algebra Lattice
open scoped bSet Flypitch Cardinal Classical

noncomputable section
namespace A4RiskSeries

open private truth namedRepeatMarginTable from A4LearningCutFormula

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedRepeat_band_fixed (r : ℕ → ℕ) (n k : ℕ) :
    (bSet.pair (bSet.of_nat n) (bSet.of_nat k) ∈ᴮ
      A4CH.namedNaturalSequence (fun i => (bSet.of_nat (r i) : bSet B))) =
      if k = r n then ⊤ else ⊥ := by
  let f (i : ℕ) : bSet B := bSet.of_nat (r i)
  have h := A4CH.namedNaturalSequence_pair f n
  by_cases hk : k = r n
  · subst k
    rw [if_pos rfl]
    exact top_unique h
  · rw [if_neg hk]
    apply le_antisymm _ bot_le
    have H := A4CH.namedNaturalSequence_functional f
    exact (bSet.eq_of_is_func_of_eq (le_top.trans H) bSet.bv_refl le_rfl (le_top.trans h)).trans_eq
      (bSet.of_nat_inj' hk)

private theorem namedRepeatMargin_fixed (r : ℕ → ℕ) (n : ℕ) (e u l : ℚ) :
    namedRepeatMargin (A4CH.namedNaturalSequence (fun i => (bSet.of_nat (r i) : bSet B))) n e u l =
      truth (u < e * min 1 ((r n : ℚ) * l)) := by
  change (⨆ k : ℕ, (bSet.pair (bSet.of_nat n) (bSet.of_nat k) ∈ᴮ
    A4CH.namedNaturalSequence (fun i => (bSet.of_nat (r i) : bSet B))) ⊓
      truth (u < e * min 1 ((k : ℚ) * l))) = _
  simp_rw [namedRepeat_band_fixed]
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases hk : k = r n
    · rw [if_pos hk,top_inf_eq,hk]
    · rw [if_neg hk,bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le (r n) (by rw [if_pos rfl,top_inf_eq])

set_option maxHeartbeats 2200000 in
theorem stagedLearningWithRepeat_fixed {I : Type} (product single : ℕ → RiskCutNames I) (r : ℕ → ℕ) :
    let R := A4CH.namedNaturalSequence (fun i => (bSet.of_nat (r i) : bSet (RandomRealProbabilityAlgebra I)))
    let d := sectionLearningRelations product single r
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
      (.cons R (.cons (fixedRiskStageTable single) (.cons (fixedRiskStageTable product) .nil)))
      stagedLearningWithRepeat .nil =
    boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
      (.cons d.margin (.cons d.lower (.cons d.upper (.cons d.order
        (.cons d.rationals (.cons d.positiveRationals .nil)))))) learningCutFormula .nil := by
  dsimp only
  rw [stagedLearningWithRepeat_realize,stagedLearningWithArithmetic_eq_stagedLearning,
    sectionLearningFormula_realize]
  let U := fun n u => riskUpperValue (product n) (rationalNameTag u)
  let L := fun n l => riskLowerValue (single n) (rationalNameTag l)
  let R := A4CH.namedNaturalSequence (fun i => (bSet.of_nat (r i) : bSet (RandomRealProbabilityAlgebra I)))
  let d := booleanNamedRepeatCutRelations U L R
  change boolean_realize_bounded_formula (S := V (RandomRealProbabilityAlgebra I))
    (.cons d.margin (.cons (fixedRiskStageTable single) (.cons (fixedRiskStageTable product)
      (.cons d.order (.cons d.rationals (.cons d.positiveRationals .nil)))))) stagedLearningFormula .nil = _
  rw [stagedLearningFormula_eq_learningCutFormula d rfl _ _
      (fun n q => (stageValue_fixedRiskStageTable .upper product n _).trans (booleanWeightedCutTable_mem U n q).symm)
      (fun n q => (stageValue_fixedRiskStageTable .lower single n _).trans (booleanWeightedCutTable_mem L n q).symm),
    learningCutFormula_realize,booleanNamedRepeatLearningCutValue]
  simp only [R,namedRepeatMargin_fixed,U,L]
  apply iInf_congr
  intro e
  apply iSup_congr
  intro m
  apply iInf_congr
  intro n
  have orderTruth : (truth (m ≤ n) : RandomRealProbabilityAlgebra I) =
      if m ≤ n then ⊤ else ⊥ := by
    by_cases h : m ≤ n <;> simp [truth,h]
  rw [orderTruth]
  congr 1
  apply iSup_congr
  intro u
  apply iSup_congr
  intro l
  have thresholdTruth : (truth (u < e.val * min 1 ((r n : ℚ) * l)) : RandomRealProbabilityAlgebra I) =
      if u < e.val * min 1 ((r n : ℚ) * l) then ⊤ else ⊥ := by
    by_cases h : u < e.val * min 1 ((r n : ℚ) * l) <;> simp [truth,h]
  exact congrArg (fun t => riskUpperValue (product n) (rationalNameTag u) ⊓
    riskLowerValue (single n) (rationalNameTag l) ⊓ t) thresholdTruth

theorem stagedLearningWithRepeat_namedIid
    (sampleGraph repeatGraph : bSet B) (single : ℕ → ModelRiskCutNames B)
    (product : ℕ → ℕ → ModelRiskCutNames B) :
    let d := A4CH.namedIidStageCutRelations sampleGraph repeatGraph single product
    let S := A4CH.namedIidSingleStageTable sampleGraph single
    let J := A4CH.namedIidProductStageTable sampleGraph repeatGraph product
    boolean_realize_bounded_formula (S := V B) (.cons repeatGraph (.cons S (.cons J .nil)))
      stagedLearningWithRepeat .nil =
    boolean_realize_bounded_formula (S := V B)
      (.cons d.margin (.cons S (.cons J (.cons d.order (.cons d.rationals (.cons d.positiveRationals .nil))))))
      stagedLearningFormula .nil := by
  dsimp only
  rw [stagedLearningWithRepeat_realize,stagedLearningWithArithmetic_eq_stagedLearning]
  rfl

#print axioms stagedLearningWithRepeat_fixed
#print axioms stagedLearningWithRepeat_namedIid

end A4RiskSeries

namespace A4MarkedCircle
open A4RiskSeries
private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra Coordinates

theorem randomModel_markedCircle_withRepeat_top :
    let R := A4CH.namedNaturalSequence (fun n => (bSet.of_nat (n+1) : bSet B))
    let S := fixedRiskStageTable (fun n => markedCircleRiskNames smallLebesgueCutFamily (n+1))
    let J := fixedRiskStageTable (fun n => markedCircleProductRiskNames smallLebesgueCutFamily (n+1) (n+1))
    (⊤ : B) ≤ boolean_realize_bounded_formula (S := V B) (.cons R (.cons S (.cons J .nil)))
      stagedLearningWithRepeat .nil := by
  dsimp only
  rw [stagedLearningWithRepeat_fixed]
  exact randomModel_markedCircle_asymptotic

#print axioms randomModel_markedCircle_withRepeat_top
end A4MarkedCircle

namespace A4CH

open A4RiskSeries

theorem collapse_fixedMarginal_withRepeat_false {G : 𝔹_collapse}
    {X Y CX CY gX gY H graph nulls samples repeats : CollapseBorelName}
    (h : G ≤ boolean_realize_bounded_formula (S := V 𝔹_collapse)
      (fixedMarginalExperimentArguments X (generatedBorelName X CX) CX gX
        Y (generatedBorelName Y CY) CY gY H samples repeats graph nulls
        (roundedCutCarrier 𝔹_collapse) (namedProbabilityCutAdditionGraph 𝔹_collapse) (checkedCut 0) (checkedCut 1))
      fixedMarginalExperimentFormula .nil)
    (template : ModelRiskCutNames 𝔹_collapse) :
    ∃ μ : NamedProbabilityCutReading G X (generatedBorelName X CX) graph nulls,
      ∃ K : ∀ k : ℕ, NamedIidTrainingRiskLaws μ k (collapseSingleReadouts k X Y H template),
        ∃ L : ∀ k r : ℕ, NamedSplitIidRiskLaws (K k).train (K k).test r (collapseProductReadouts r (K k).d template),
          let S := namedIidSingleStageTable samples (fun k => atomicGridNames (K k).d)
          let J := namedIidProductStageTable samples repeats (fun k r => atomicGridNames (L k r).d)
          G ≤ (boolean_realize_bounded_formula (S := V 𝔹_collapse)
            (.cons repeats (.cons S (.cons J .nil))) stagedLearningWithRepeat .nil)ᶜ := by
  obtain ⟨μ,K,L,hG⟩ := exists_collapse_fixedMarginal_staged_false h template
  refine ⟨μ,K,L,?_⟩
  dsimp only
  rw [stagedLearningWithRepeat_namedIid]
  exact hG

#print axioms collapse_fixedMarginal_withRepeat_false
end A4CH
