import A4CHNamedBayesRiskLower
import A4CHNamedReferenceGraph
import A4CHNamedBayesSupportRecode

/-! Assemble the strict product-risk lower cut through the literal
test-first grid and the finite-prior Bayes certificate. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B I J : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype I] [Fintype J]

/-- Local data extracted from the actual per-rule test-first section and
training-sublevel laws. The Bayes-cell integration is a separate fact about
the reference product measure. -/
structure NamedRuleBayesMesh (Γ : B) (d : ModelRiskCutNames B) (rule : bSet B)
    (target : I → bSet B) (π : RationalPrior I) (v : J → ℚ) (μ : bSet B → bSet B)
    (m : ℕ) (jointMass : J → bSet B) where
  score : I ⊕ J → NamedUnitTrainingScore Γ d.training d.trainComplete
  exceptional : bSet B
  null : Γ ≤ exceptional ∈ᴮ d.trainNull
  measured : Γ ≤ exceptional ∈ᴮ d.trainComplete
  zero : Γ ≤ μ exceptional =ᴮ checkedCut 0
  evaluate : ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ exceptional)ᶜ ≤
    sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (target i) s
      d.testing d.testMeasure ((score (.inl i)).value s)
  compare : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ exceptional)ᶜ ≤
    finiteWeightedCut π.mass (fun i => (score (.inl i)).value s) ⊆ᴮ
      finiteWeightedCut v (fun j => (score (.inr j)).value s)
  lowerFubini : ∀ j, Γ ≤ namedScoreGridSum (score (.inr j)) μ m (fun k => cutMeshValue m k.val) ⊆ᴮ jointMass j

set_option maxHeartbeats 2100000 in
/-- A strict finite-prior Bayes cap yields the actual first-order uniform
risk lower cut, processing every admissible rule on its own condition. -/
theorem riskLowerValue_of_namedFinitePriorBayes {Γ : B}
    (d : ModelRiskCutNames B) (target : I → bSet B)
    (π : RationalPrior I) (v : J → ℚ) (hv : ∀ j, 0 ≤ v j)
    (hTar : ∀ i, Γ ≤ target i ∈ᴮ d.targets)
    {μ : bSet B → bSet B} (hμ : NamedFiniteCutLaw Γ d.training d.trainComplete μ)
    (hOne : Γ ≤ μ d.training =ᴮ checkedCut 1) (trainBorel : bSet B)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNullIdeal : Γ ≤ A4CodedNull.sigmaIdealClosureValue d.trainNull)
    (hFloor : d.floor = modelFloorGraph B) (hR : d.reals = roundedCutCarrier B)
    (hTestFunc : Γ ≤ bSet.is_func d.testMeasure)
    (hTrainEval : ∀ E, Γ ⊓ (E ∈ᴮ d.trainComplete) ≤ bSet.pair E (μ E) ∈ᴮ d.trainMeasure)
    (β u : ℚ) (hStrict : u < 1-β) (jointMass : J → bSet B)
    (hBayesCap : Γ ≤ finiteWeightedCut v jointMass ⊆ᴮ checkedCut β)
    (hScores : ∀ rule m, 0 < m →
      Nonempty (NamedRuleBayesMesh (Γ ⊓ d.admissible rule) d rule target π v μ m jointMass))
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hAdd : d.addWeight = modelWeightedAddGraph B) (hCmp : d.gridLess = modelGridLessGraph B)
    (hOrder : ∀ j m : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) =
      if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hRat : ∀ q : ℚ, Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hLess : ∀ q : ℚ, u < q → Γ ≤ bSet.pair (rationalTag u) (rationalTag q) ∈ᴮ d.ratLess) :
    Γ ≤ riskLowerValue d (rationalTag u) := by
  obtain ⟨q,hu,hq⟩ := exists_between hStrict
  let gap := 1-q-β
  have hg : 0 < gap := by unfold gap; linarith
  let V : ℚ := ∑ j, v j
  have hV : 0 ≤ V := Finset.sum_nonneg (fun j _ => hv j)
  obtain ⟨m,hm⟩ := exists_nat_gt ((V+1)/gap)
  have hmPos : 0 < m := by
    have hm' : 0 < (m:ℚ) := (div_nonneg (by positivity : 0 ≤ V+1) hg.le).trans_lt hm
    exact_mod_cast hm'
  have hmQ : 0 < (m:ℚ) := by exact_mod_cast hmPos
  have hErr : β + V/(m:ℚ) < 1-q-1/(m:ℚ) := by
    have h := (div_lt_iff₀ hmQ).mpr (show V+1 < gap*(m:ℚ) from by
      rw [mul_comm]
      exact (div_lt_iff₀ hg).mp hm)
    rw [add_div] at h
    unfold gap at h
    linarith
  unfold riskLowerValue
  refine le_iSup_of_le (rationalTag q) (le_inf (hRat q) (le_inf (hLess q hu) ?_))
  apply le_iInf
  intro rule
  rw [← deduction]
  let Δ := Γ ⊓ d.admissible rule
  have hΔ : Δ ≤ Γ := inf_le_left
  obtain ⟨s⟩ := hScores rule m hmPos
  have hs := namedFinitePrior_testFirst_bayesRiskLower d rule target π v hv s.score (hμ.on hΔ)
    (hΔ.trans hOne) s.exceptional trainBorel s.null s.measured s.zero hComplete
    (hΔ.trans hNullIdeal) hFloor hR (hΔ.trans hTestFunc)
    s.evaluate (fun E => (inf_le_inf_right _ hΔ).trans (hTrainEval E)) s.compare
    m hmPos q β jointMass s.lowerFubini (hΔ.trans hBayesCap) hErr hNatZero (hΔ.trans hRealZero)
    hAdd hCmp (fun j => hOrder j m) hSucc
  refine (le_inf le_rfl hs).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  refine le_iSup_of_le (target i) (le_inf (inf_le_left.trans (hΔ.trans (hTar i))) ?_)
  refine le_iSup_of_le (bSet.of_nat m) (le_inf (le_top.trans bSet.of_nat_mem_omega) (le_inf ?_ inf_le_right))
  rw [hNatZero,bSet.of_nat_inj' (ne_of_gt hmPos),compl_bot]
  exact le_top

#print axioms riskLowerValue_of_namedFinitePriorBayes

end A4CH
