import A4CHMixedRuleRiskUpper

/-! Assemble coherent charge, test-first success and the literal upper
risk cut of a single actual named predictor. -/

open A4Borel A4CodedNull A4SectionRisk A4BooleanReal Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Upper simple-integral control for an actual named product law.
Its inputs are a joint measurable event and its genuine measurable
test-section probability. -/
def namedProductUpperFubini {Γ : B} {d : ModelRiskCutNames B} {σ : bSet B}
    (joint train : bSet B → bSet B) : Prop :=
  ∀ (H : bSet B) (f : NamedUnitTrainingScore Γ d.training d.trainComplete),
    (Γ ≤ H ∈ᴮ σ) →
    (∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤
      bSet.pair (namedRelationSection d.testing H s) (f.value s) ∈ᴮ d.testMeasure) →
    ∀ m : ℕ, 0 < m →
      Γ ≤ joint H ⊆ᴮ namedScoreGridSum f train m (fun j => cutMeshValue m (j.val+1))

/-- The high-score event's actual dominated charge and the named
test-first comparison for the actual learner at one target. -/
structure NamedRuleTargetUpper (Γ : B) (d : ModelRiskCutNames B)
    (rule t : bSet B) (c : ℚ) where
  H : bSet B
  jointFamily : bSet B
  jointMass : bSet B → bSet B
  charge : bSet B → bSet B
  train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull
  highScore : NamedUnitTrainingScore Γ d.training d.trainComplete
  ruleScore : NamedUnitTrainingScore Γ d.training d.trainComplete
  exception : bSet B
  exception_measurable : Γ ≤ exception ∈ᴮ d.trainComplete
  exception_null : Γ ≤ train.mass exception =ᴮ checkedCut 0
  joint : NamedFiniteCutLaw Γ (bSet.prod d.training d.testing) jointFamily jointMass
  joint_one : Γ ≤ jointMass (bSet.prod d.training d.testing) =ᴮ checkedCut 1
  coherentCharge : NamedFiniteCutLaw Γ (bSet.prod d.training d.testing) jointFamily charge
  high_measurable : Γ ≤ H ∈ᴮ jointFamily
  high_value : ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤
    bSet.pair (namedRelationSection d.testing H s) (highScore.value s) ∈ᴮ d.testMeasure
  rule_value : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ exception)ᶜ ≤
    bSet.pair (namedModelSuccessSection d rule t s) (ruleScore.value s) ∈ᴮ d.testMeasure
  domination : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ exception)ᶜ ≤ highScore.value s ⊆ᴮ ruleScore.value s
  charge_total : Γ ≤ checkedCut c ⊆ᴮ charge (bSet.prod d.training d.testing)
  charge_half : Γ ≤ charge (namedRelativeComplement (bSet.prod d.training d.testing) H) ⊆ᴮ
    scaleCut (1/2) (jointMass (namedRelativeComplement (bSet.prod d.training d.testing) H))
  charge_domination : Γ ≤ charge H ⊆ᴮ jointMass H
  fubini : namedProductUpperFubini (Γ := Γ) (d := d) (σ := jointFamily) jointMass train.mass

/-- The actual model cut is forced once the given single predictor
satisfies the strict-majority construction on each target band. Its loss
is controlled at every internal mesh by at most twice the charge defect. -/
theorem modelRiskUpper_of_coherent_high_scores {Γ : B} (d : ModelRiskCutNames B)
    (rule trainBorel threshold : bSet B) (c q : ℚ) (hThreshold : 2*(1-c) ≤ q)
    (arith : NamedUpperGridArithmetic Γ d)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNullIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull)
    (hTrain : Γ ≤ bSet.is_func d.trainMeasure) (hTest : Γ ≤ bSet.is_func d.testMeasure)
    (hQ : Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hLt : Γ ≤ bSet.pair (rationalTag q) threshold ∈ᴮ d.ratLess)
    (hRule : Γ ≤ d.admissible rule)
    (hTarget : ∀ t : bSet B, Nonempty (NamedRuleTargetUpper (Γ ⊓ (t ∈ᴮ d.targets)) d rule t c)) :
    Γ ≤ riskUpperValue d threshold := by
  apply modelRiskUpper_of_checked_noBelow d rule threshold q arith.natZero hQ hLt hRule
  intro t m hm
  let Δ := Γ ⊓ (t ∈ᴮ d.targets)
  let P := Classical.choice (hTarget t)
  have hArith : NamedUpperGridArithmetic Δ d :=
    ⟨arith.reals,arith.floor,arith.weightedAdd,inf_le_left.trans arith.weightedAddFunction,
      arith.less,arith.natZero,inf_le_left.trans arith.realZero,inf_le_left.trans arith.succFunction,
      fun _ _ h => inf_le_left.trans (arith.order _ _ h),fun j => inf_le_left.trans (arith.succ j)⟩
  have hHigh := namedMajorityHigh_massLower c P.joint P.coherentCharge P.high_measurable
    P.joint_one P.charge_total P.charge_half P.charge_domination
  have hCheck : Δ ≤ checkedCut (1-q) ⊆ᴮ checkedCut (1-2*(1-c)) := by
    rw [checkedCut_subset_checked,if_pos (by linarith)]
    exact le_top
  exact modelRuleGrid_noBelow_of_high d rule t P.exception trainBorel (P.jointMass P.H) q hArith
    P.highScore P.ruleScore P.train hComplete (inf_le_left.trans hNullIdeal) P.exception_measurable
    P.exception_null (inf_le_left.trans hTrain) (inf_le_left.trans hTest) P.rule_value P.domination
    (bSet.subset_trans' hCheck hHigh) m hm (P.fubini P.H P.highScore P.high_measurable P.high_value m hm)

#print axioms modelRiskUpper_of_coherent_high_scores

end A4CH
