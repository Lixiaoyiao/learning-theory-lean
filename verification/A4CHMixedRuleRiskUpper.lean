import A4CHMixedRuleGridCell
import A4CHMixedScoreGrid
import A4CHNamedMajorityHighMass
import A4BooleanGridAddition

/-! The quantitative CH predictor bound on the literal first-order
risk cut, using the upper-integral Fubini property only for the
joint high-score event. -/

open A4Borel A4CodedNull A4SectionRisk A4BooleanReal Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem modelGridPartialCut_tailfold (m : ℕ) (mass : ℕ → bSet B) (j : ℕ) :
    modelGridPartialCut m mass j = weightedCutTailFold (fun i => cutMeshValue m i) mass j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [modelGridPartialCut,weightedCutTailFold,ih]; rfl

private theorem modelRuleGridSum_eq_trace {Γ : B} (d : ModelRiskCutNames B)
    (g : NamedUnitTrainingScore Γ d.training d.trainComplete)
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull) (m : ℕ) :
    Γ ≤ namedScoreGridSum g μ.mass m (fun j => cutMeshValue m j.val) =ᴮ
      modelGridPartialCut m (fun j => μ.mass (g.meshCell m j)) (m+1) := by
  rw [modelGridPartialCut_tailfold]
  exact finiteWeightedCut_fin_tailFold (fun j => cutMeshValue m j) (fun j => μ.mass (g.meshCell m j)) _
    (fun j _ => (le_inf le_rfl (g.meshCell_measurable μ.finite.sigma m j)).trans (μ.finite.typed _))

/-- Arithmetic graph interpretations used by the ordinary named grid.
They are independent of the law, the rule, and the risk threshold. -/
structure NamedUpperGridArithmetic (Γ : B) (d : ModelRiskCutNames B) : Prop where
  reals : d.reals = roundedCutCarrier B
  floor : d.floor = modelFloorGraph B
  weightedAdd : d.addWeight = modelWeightedAddGraph B
  weightedAddFunction : Γ ≤ bSet.is_func d.addWeight
  less : d.gridLess = modelGridLessGraph B
  natZero : d.natZero = bSet.of_nat 0
  realZero : Γ ≤ d.realZero =ᴮ checkedCut 0
  succFunction : Γ ≤ bSet.is_func d.succ
  order : ∀ m j : ℕ, j ≤ m → Γ ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder
  succ : ∀ j : ℕ, Γ ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ

/-- The genuine grid of the actual mixed learner cannot witness excess
risk if its test-first success dominates the high-score sections off a
named null set. The only joint-law interface is the upper mesh inequality
for the high-score event, in its usual Fubini direction. -/
theorem modelRuleGrid_noBelow_of_high {Γ : B} (d : ModelRiskCutNames B)
    (rule t N trainBorel highMass : bSet B) (q : ℚ) (arith : NamedUpperGridArithmetic Γ d)
    (f g : NamedUnitTrainingScore Γ d.training d.trainComplete)
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNullIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull)
    (hN : Γ ≤ N ∈ᴮ d.trainComplete) (hZero : Γ ≤ μ.mass N =ᴮ checkedCut 0)
    (hTrain : Γ ≤ bSet.is_func d.trainMeasure) (hTest : Γ ≤ bSet.is_func d.testMeasure)
    (hRead : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      bSet.pair (namedModelSuccessSection d rule t s) (g.value s) ∈ᴮ d.testMeasure)
    (hAbove : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤ f.value s ⊆ᴮ g.value s)
    (hHigh : Γ ≤ checkedCut (1-q) ⊆ᴮ highMass) (m : ℕ) (hm : 0 < m)
    (hFubini : Γ ≤ highMass ⊆ᴮ namedScoreGridSum f μ.mass m (fun j => cutMeshValue m (j.val+1))) :
    Γ ≤ (d.below rule t (bSet.of_nat m) (rationalTag q))ᶜ := by
  let mass (j : ℕ) := μ.mass (g.meshCell m j)
  have hMassTyped (j : ℕ) : Γ ≤ mass j ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl (g.meshCell_measurable μ.finite.sigma m j)).trans (μ.finite.typed _)
  have hCell (j : ℕ) : Γ ≤ modelCellMassValue d rule t m j (mass j) :=
    namedRuleGridCell_mass d rule t N trainBorel g μ hComplete hNullIdeal hN hZero
      arith.reals arith.floor hTest hRead m j hm
  have hTraceTyped (j : ℕ) : Γ ≤ modelGridPartialCut m mass j ∈ᴮ roundedCutCarrier B := by
    rw [modelGridPartialCut_tailfold]
    exact weightedCutTailFold_typed _ _ _ (fun k _ => hMassTyped k)
  have hAdd (j : ℕ) : Γ ≤ bSet.pair (modelGridWeightKey m j (mass j) (modelGridPartialCut m mass j))
      (modelGridPartialCut m mass (j+1)) ∈ᴮ d.addWeight := by
    rw [arith.weightedAdd]
    exact (modelWeightedAddGraph_eval m j _ _ (hMassTyped j) (hTraceTyped j)).trans inf_le_right
  have hStrict : Γ ≤ ⨅ u : bSet B, (bSet.pair (bSet.pair (bSet.of_nat m) u) (rationalTag q) ∈ᴮ d.gridLess) ⟹
      namedStrictCutBelowChecked u (1-q-1/(m:ℚ)) := by
    rw [arith.less]
    apply le_iInf
    intro u
    rw [← deduction]
    exact modelGridLessGraph_certifies_strict m q u inf_le_right
  have hAcc := namedScoreGrid_accuracy_of_high f g μ.finite μ.one N hN hZero hAbove m hm _ hHigh hFubini
  have hAcc' : Γ ≤ checkedCut (1-q) ⊆ᴮ addCut (modelGridPartialCut m mass (m+1)) (checkedCut (1/(m:ℚ))) :=
    bSet.bv_rw'' (addCut_congr (modelRuleGridSum_eq_trace d g μ m) bSet.bv_refl) hAcc bSet.B_ext_subset_right
  exact modelGrid_noBelow_of_accuracyLower d rule t m mass q arith.natZero arith.realZero arith.succFunction
    arith.weightedAddFunction hTrain (arith.order m) (fun j _ => arith.succ j) (fun j _ => hCell j)
    (fun j _ => hAdd j) (fun j _ => hMassTyped j) hStrict hAcc'

#print axioms modelRuleGrid_noBelow_of_high

end A4CH
