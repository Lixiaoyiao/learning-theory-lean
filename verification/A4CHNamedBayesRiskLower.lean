import A4CHNamedScoreRiskWitness

/-! Integrate the test-first finite-prior Bayes bound and replay a
literal grid witness on the actual completed training probability graph. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B I J : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype I] [Fintype J]
variable {Γ : B}

set_option maxHeartbeats 1900000 in
/-- The sectionwise prior comparison forces one actual strict risk-grid
witness. The only product-experiment input is lower-step integration on
the named Bayes cells, and success measurability is test-first. -/
theorem namedFinitePrior_testFirst_bayesRiskLower
    (d : ModelRiskCutNames B) (rule : bSet B) (target : I → bSet B)
    (π : RationalPrior I) (v : J → ℚ) (hv : ∀ j, 0 ≤ v j)
    (f : I ⊕ J → NamedUnitTrainingScore Γ d.training d.trainComplete)
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ d.training d.trainComplete μ)
    (hOne : Γ ≤ μ d.training =ᴮ checkedCut 1)
    (N trainBorel : bSet B) (hN : Γ ≤ N ∈ᴮ d.trainNull) (hNMeasured : Γ ≤ N ∈ᴮ d.trainComplete)
    (hZero : Γ ≤ μ N =ᴮ checkedCut 0)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNullIdeal : Γ ≤ A4CodedNull.sigmaIdealClosureValue d.trainNull)
    (hFloor : d.floor = modelFloorGraph B) (hR : d.reals = roundedCutCarrier B)
    (hTestFunc : Γ ≤ bSet.is_func d.testMeasure)
    (hTestEval : ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (target i) s
        d.testing d.testMeasure ((f (.inl i)).value s))
    (hTrainEval : ∀ E, Γ ⊓ (E ∈ᴮ d.trainComplete) ≤ bSet.pair E (μ E) ∈ᴮ d.trainMeasure)
    (hPoint : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      finiteWeightedCut π.mass (fun i => (f (.inl i)).value s) ⊆ᴮ finiteWeightedCut v (fun j => (f (.inr j)).value s))
    (m : ℕ) (hm : 0 < m) (q β : ℚ) (jointMass : J → bSet B)
    (hFubini : ∀ j, Γ ≤ namedScoreGridSum (f (.inr j)) μ m (fun k => cutMeshValue m k.val) ⊆ᴮ jointMass j)
    (hBayesCap : Γ ≤ finiteWeightedCut v jointMass ⊆ᴮ checkedCut β)
    (hStrict : β + (∑ j, v j)/(m:ℚ) < 1-q-1/(m:ℚ))
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hAdd : d.addWeight = modelWeightedAddGraph B) (hCmp : d.gridLess = modelGridLessGraph B)
    (hOrder : ∀ j : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) =
      if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ) :
    Γ ≤ ⨆ i, d.below rule (target i) (bSet.of_nat m) (rationalTag q) := by
  let p (i : I) (j : ℕ) := μ ((f (.inl i)).meshCell m j)
  have hType (i : I) (j : ℕ) (_ : j ≤ m) : Γ ≤ p i j ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl ((f (.inl i)).meshCell_measurable hμ.sigma m j)).trans (hμ.typed _)
  have hCell (i : I) (j : ℕ) (_ : j ≤ m) : Γ ≤ namedModelGridCellMass d rule (target i) m j (p i j) :=
    literalGridCell_probability_completed d rule (target i) N trainBorel (f (.inl i)) hμ
      hComplete hNullIdeal hN hNMeasured hZero hFloor hR hTestFunc (hTestEval i) hTrainEval m j hm
  have h := weightedScoreGrid_lower_le_Bayes_add_error f π.mass v π.nonneg hv hμ hOne
    N hNMeasured hZero hPoint m hm jointMass hFubini
  let δ : ℚ := (∑ j, v j)/(m:ℚ)
  have hCap : Γ ≤ addCut (finiteWeightedCut v jointMass) (checkedCut δ) ⊆ᴮ checkedCut (β+δ) :=
    bSet.bv_rw'' (le_top.trans (addCut_checked β δ))
      (addCut_subset_mono hBayesCap bSet.subset_self) bSet.B_ext_subset_right
  exact namedFinitePrior_exists_literal_below d rule target m p q π hNatZero hRealZero hR hAdd hCmp
    hOrder hSucc hType hCell hStrict (bSet.subset_trans' h hCap)

#print axioms namedFinitePrior_testFirst_bayesRiskLower

end A4CH
