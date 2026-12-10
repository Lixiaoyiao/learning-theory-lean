import A4StagedLearningArithmeticModels

/-! Monotonicity of the actual staged separation under replacement of
candidate cuts by larger cuts on the current Boolean condition. -/

open Fol Lattice A4SectionRisk A4LearningCuts
open scoped bSet Flypitch Classical

noncomputable section
namespace A4RiskSeries

open private truth namedRepeatMarginTable from A4LearningCutFormula

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def checkedStageComparison (repeats : bSet B) (upper lower : ℕ → ℚ → B) : B :=
  ⨅ e : {e : ℚ // 0 < e}, ⨆ m : ℕ, ⨅ n : ℕ, truth (m ≤ n) ⟹
    ⨆ u : ℚ, ⨆ l : ℚ, upper n u ⊓ lower n l ⊓ namedRepeatMargin repeats n e.val u l

theorem stagedLearningWithRepeat_eq_checkedStageComparison (repeats single product : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons repeats (.cons single (.cons product .nil))) stagedLearningWithRepeat .nil =
    checkedStageComparison repeats
      (fun n q => stageValue .upper (modelRationalNameTag q) (bSet.of_nat n) product)
      (fun n q => stageValue .lower (modelRationalNameTag q) (bSet.of_nat n) single) := by
  let upper (n : ℕ) (q : ℚ) := stageValue .upper (modelRationalNameTag q) (bSet.of_nat n) product
  let lower (n : ℕ) (q : ℚ) := stageValue .lower (modelRationalNameTag q) (bSet.of_nat n) single
  let d := booleanNamedRepeatCutRelations upper lower repeats
  rw [stagedLearningWithRepeat_realize,stagedLearningWithArithmetic_eq_stagedLearning]
  change boolean_realize_bounded_formula (S := V B)
    (.cons d.margin (.cons single (.cons product (.cons d.order
      (.cons d.rationals (.cons d.positiveRationals .nil)))))) stagedLearningFormula .nil = _
  rw [stagedLearningFormula_eq_learningCutFormula d rfl product single
      (fun n q => (booleanWeightedCutTable_mem upper n q).symm)
      (fun n q => (booleanWeightedCutTable_mem lower n q).symm),
    learningCutFormula_realize,booleanNamedRepeatLearningCutValue]
  rfl

private def comparisonAt (repeats : bSet B) (upper lower : ℕ → ℚ → B) (e : ℚ) (n : ℕ) : B :=
  ⨆ u : ℚ, ⨆ l : ℚ, upper n u ⊓ lower n l ⊓ namedRepeatMargin repeats n e u l

theorem checkedStageComparison_mono_on {G : B} (repeats : bSet B)
    {upper lower newUpper newLower : ℕ → ℚ → B}
    (hU : ∀ (n : ℕ) (q : ℚ), G ⊓ upper n q ≤ newUpper n q)
    (hL : ∀ (n : ℕ) (q : ℚ), G ⊓ lower n q ≤ newLower n q) :
    G ⊓ checkedStageComparison repeats upper lower ≤ checkedStageComparison repeats newUpper newLower := by
  have ha (e : ℚ) (n : ℕ) : G ⊓ comparisonAt repeats upper lower e n ≤
      comparisonAt repeats newUpper newLower e n := by
    unfold comparisonAt
    rw [inf_iSup_eq']
    apply iSup_le
    intro u
    apply le_iSup_of_le u
    rw [inf_iSup_eq']
    apply iSup_le
    intro l
    apply le_iSup_of_le l
    exact le_inf (le_inf
      ((le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans (hU n u))
      ((le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans (hL n l)))
      (inf_le_right.trans inf_le_right)
  apply le_iInf
  intro e
  refine (inf_le_inf_left G (iInf_le _ e)).trans ?_
  change (G ⊓ ⨆ m : ℕ, ⨅ n : ℕ, truth (m ≤ n) ⟹ comparisonAt repeats upper lower e.val n) ≤
    ⨆ m : ℕ, ⨅ n : ℕ, truth (m ≤ n) ⟹ comparisonAt repeats newUpper newLower e.val n
  rw [inf_iSup_eq']
  apply iSup_le
  intro m
  apply le_iSup_of_le m
  apply le_iInf
  intro n
  apply _root_.deduction.mp
  let D := (G ⊓ ⨅ j : ℕ, truth (m ≤ j) ⟹ comparisonAt repeats upper lower e.val j) ⊓ truth (m ≤ n)
  have he : D ≤ truth (m ≤ n) ⟹ comparisonAt repeats upper lower e.val n :=
    inf_le_left.trans (inf_le_right.trans (iInf_le _ n))
  exact (le_inf (inf_le_left.trans inf_le_left) ((le_inf he inf_le_right).trans bv_imp_elim)).trans (ha e.val n)

theorem stagedLearningWithRepeat_mono_on {G : B} (repeats single product newSingle newProduct : bSet B)
    (hU : ∀ (n : ℕ) (q : ℚ), G ⊓ stageValue .upper (modelRationalNameTag q) (bSet.of_nat n) product ≤
      stageValue .upper (modelRationalNameTag q) (bSet.of_nat n) newProduct)
    (hL : ∀ (n : ℕ) (q : ℚ), G ⊓ stageValue .lower (modelRationalNameTag q) (bSet.of_nat n) single ≤
      stageValue .lower (modelRationalNameTag q) (bSet.of_nat n) newSingle) :
    G ⊓ boolean_realize_bounded_formula (S := V B)
      (.cons repeats (.cons single (.cons product .nil))) stagedLearningWithRepeat .nil ≤
    boolean_realize_bounded_formula (S := V B)
      (.cons repeats (.cons newSingle (.cons newProduct .nil))) stagedLearningWithRepeat .nil := by
  rw [stagedLearningWithRepeat_eq_checkedStageComparison,stagedLearningWithRepeat_eq_checkedStageComparison]
  exact checkedStageComparison_mono_on repeats hU hL

#print axioms stagedLearningWithRepeat_mono_on
end A4RiskSeries
