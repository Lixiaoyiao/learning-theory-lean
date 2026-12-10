import A4CHNamedPurePolicies
import A4CHNamedFiniteMinimax
import A4CHFiniteCutLinear
import A4CHNamedFiniteCutLaw

/-! Finite-prior feasibility for actual named success probabilities on
arbitrary measurable input paths. The finite matrix consists of the
measures of the realized pure policies' success events. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior
open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {I : Type} [Fintype I] [Nonempty I]

/-- For each prior and cell, use an index carrying a Bayes label. If the
maximizing label is unrealized, all labels for that observation score zero. -/
def maximizingPatternPolicy (π : RationalPrior I) : PatternPolicy I :=
  fun p o => if h : ∃ i, p.2 i = bayesLabel (pointExperiment p.1 p.2) π.law o
    then h.choose else Classical.choice ‹Nonempty I›

private theorem maximizingPatternPolicy_score (π : RationalPrior I) (p : BayesPattern I) (o : I → Bool) :
    score (pointExperiment p.1 p.2) π.law o (p.2 (maximizingPatternPolicy π p o)) =
      score (pointExperiment p.1 p.2) π.law o (bayesLabel (pointExperiment p.1 p.2) π.law o) := by
  let E := pointExperiment p.1 p.2
  let y := bayesLabel E π.law o
  by_cases h : ∃ i, p.2 i = y
  · have he : p.2 (maximizingPatternPolicy π p o) = y := by
      unfold maximizingPatternPolicy
      rw [dif_pos h]
      exact h.choose_spec
    rw [he]
  · have hz : score E π.law o y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hNe : (o,y) ≠ (p.1 i,p.2 i) := fun he => h ⟨i,(congrArg Prod.snd he).symm⟩
      change (π.law.mass i) * (Law.point (p.1 i,p.2 i)).mass (o,y) = 0
      simp only [Law.point,if_neg hNe,mul_zero]
    change score E π.law o (p.2 (maximizingPatternPolicy π p o)) = score E π.law o y
    exact le_antisymm (score_le_bayesLabel E π.law o _) (hz.trans_le (score_nonneg E π.law o _))

def policyWinWeight (s : PatternPolicy I) (p : BayesPattern I) (i : I) : ℚ :=
  if policyWins s p i then 1 else 0

theorem maximizingPatternPolicy_attains (π : RationalPrior I) (p : BayesPattern I) :
    π.expect (policyWinWeight (maximizingPatternPolicy π) p) = bayesPatternWeight π p := by
  apply (Rat.cast_inj (α := ℝ)).mp
  rw [π.cast_expect,bayesPatternWeight_cast]
  let E := pointExperiment p.1 p.2
  let s := maximizingPatternPolicy π
  let R (o : I → Bool) := Law.point (p.2 (s p o))
  have hA (i : I) : (policyWinWeight s p i : ℝ) = accuracy E R i := by
    change _ = (Law.point (p.1 i,p.2 i)).expect (fun pair => (R pair.1).mass pair.2)
    rw [Law.expect_point]
    change _ = (Law.point (p.2 (s p (p.1 i)))).mass (p.2 i)
    by_cases h : p.2 i = p.2 (s p (p.1 i))
    · simp [policyWinWeight,policyWins,h,Law.point]
    · simp [policyWinWeight,policyWins,h,Law.point]
  change π.law.expect (fun i => (policyWinWeight s p i : ℝ)) = _
  simp only [hA]
  rw [average_accuracy_eq,bayesAccuracy]
  apply Finset.sum_congr rfl
  intro o _
  change (∑ y, score E π.law o y * (Law.point (p.2 (s p o))).mass y) = _
  have h' :
      (∑ y, score E π.law o y * (Law.point (p.2 (s p o))).mass y) =
        score E π.law o (p.2 (s p o)) := by
    simpa only [Law.expect, mul_comm] using
      (Law.expect_point (p.2 (s p o)) (score E π.law o))
  exact h'.trans (maximizingPatternPolicy_score π p o)

omit [Nonempty I] in
theorem namedPolicySuccess_mass_eq {Γ : B} {Z σ obs lab : bSet B} {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ Z σ μ) (t : I → bSet B) (s : PatternPolicy I) (i : I)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Γ Z obs t) (hL : NamedLookupsOn Γ Z lab t)
    (hObs : ∀ j k, Γ ≤ graphAgreementEvent Z obs (t j) (t k) ∈ᴮ σ)
    (hLab : ∀ j k, Γ ≤ graphAgreementEvent Z lab (t j) (t k) ∈ᴮ σ) :
    Γ ≤ μ (namedPolicySuccess Z obs lab t s (t i)) =ᴮ
      finiteWeightedCut (fun p => policyWinWeight s p i) (fun p => μ (namedBayesPattern Z obs lab t p)) := by
  let E := namedBayesPattern Z obs lab t
  have hSet := namedPolicySuccess_eq_pattern_union Z obs lab t s i ho hl hO hL
  have hEval := (le_inf le_rfl hSet).trans (law.congr _ _)
  exact bSet.bv_trans hEval (namedFiniteCutLaw_union_mask law E (fun p => policyWins s p i)
    (fun p => namedBayesPattern_sigma t p law.sigma hObs hLab)
    (fun _ _ hp => le_top.trans (namedBayesPattern_disjoint Z obs lab t hp)))

set_option maxHeartbeats 1250000 in
/-- The expectation at the maximizing policy is the actual named Bayes
value, not just a bound in a separate finite experiment. -/
theorem namedPolicySuccess_maximizes_prior {Γ : B} {Z σ obs lab : bSet B} {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ Z σ μ) (t : I → bSet B) (π : RationalPrior I)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Γ Z obs t) (hL : NamedLookupsOn Γ Z lab t)
    (hObs : ∀ j k, Γ ≤ graphAgreementEvent Z obs (t j) (t k) ∈ᴮ σ)
    (hLab : ∀ j k, Γ ≤ graphAgreementEvent Z lab (t j) (t k) ∈ᴮ σ) :
    Γ ≤ finiteWeightedCut π.mass (fun i => μ (namedPolicySuccess Z obs lab t (maximizingPatternPolicy π) (t i)))
      =ᴮ namedFinitePriorBayesExpectation Z obs lab t μ π := by
  let s := maximizingPatternPolicy π
  let C (p : BayesPattern I) := μ (namedBayesPattern Z obs lab t p)
  have hPhase : Γ ≤ finiteWeightedCut π.mass (fun i => μ (namedPolicySuccess Z obs lab t s (t i))) =ᴮ
      finiteWeightedCut π.mass (fun i => finiteWeightedCut (fun p => policyWinWeight s p i) C) :=
    finiteWeightedCut_congr _ _ _ (fun i => namedPolicySuccess_mass_eq law t s i ho hl hO hL hObs hLab)
  have hType (p : BayesPattern I) : Γ ≤ C p ∈ᴮ roundedCutCarrier B :=
    (le_inf le_rfl (namedBayesPattern_sigma t p law.sigma hObs hLab)).trans (law.typed _)
  have hC := finiteWeightedCut_compose π.mass (fun i p => policyWinWeight s p i) C π.nonneg
    (fun i p => by by_cases h : policyWins s p i = true <;> simp [policyWinWeight,h]) hType
  have hWeight : (fun p : BayesPattern I => ∑ i, π.mass i * policyWinWeight s p i) = bayesPatternWeight π :=
    funext (maximizingPatternPolicy_attains π)
  exact bSet.bv_trans hPhase (hC.trans_eq (by simp only [hWeight,namedFinitePriorBayesExpectation,C]))

set_option maxHeartbeats 1000000 in
/-- For any finite support, the actual named joint law yields a finite
rational mixture guaranteeing the desired uniform threshold locally. -/
theorem namedFinitePrior_mixedFeasible {Γ : B} {Z σ obs lab : bSet B} {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ Z σ μ) (t : I → bSet B)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Γ Z obs t) (hL : NamedLookupsOn Γ Z lab t)
    (hObs : ∀ j k, Γ ≤ graphAgreementEvent Z obs (t j) (t k) ∈ᴮ σ)
    (hLab : ∀ j k, Γ ≤ graphAgreementEvent Z lab (t j) (t k) ∈ᴮ σ)
    {a c : ℚ} (hac : a < c)
    (hPrior : ∀ π : RationalPrior I, Γ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation Z obs lab t μ π) :
    Γ ≤ ⨆ p : RationalPrior (PatternPolicy I), ⨅ i, checkedCut a ⊆ᴮ
      finiteWeightedCut p.mass (fun s => μ (namedPolicySuccess Z obs lab t s (t i))) := by
  let C (i : I) (s : PatternPolicy I) := μ (namedPolicySuccess Z obs lab t s (t i))
  have hEvent (i : I) (s : PatternPolicy I) : Γ ≤ namedPolicySuccess Z obs lab t s (t i) ∈ᴮ σ :=
    namedPolicySuccess_sigma t s (t i) law.sigma hObs hLab (hObs i) (hLab i)
  refine namedFiniteMinimax_mixedPolicy C
    (fun i s => (le_inf le_rfl (hEvent i s)).trans (law.typed _))
    (fun i s => (le_inf le_rfl (hEvent i s)).trans (law.nonnegative _))
    (fun i s => (le_inf le_rfl (hEvent i s)).trans (law.bounded _)) hac (fun π => ?_)
  apply le_iSup_of_le (maximizingPatternPolicy π)
  have he := namedPolicySuccess_maximizes_prior law t π ho hl hO hL hObs hLab
  exact bSet.bv_rw'' (bSet.bv_symm he) (hPrior π) bSet.B_ext_subset_right

omit [Nonempty I] in
def namedPolicyFloor (Z obs lab : bSet B) (t : I → bSet B) (μ : bSet B → bSet B) (a : ℚ)
    (p : RationalPrior (PatternPolicy I)) : B :=
  ⨅ i, checkedCut a ⊆ᴮ finiteWeightedCut p.mass (fun s => μ (namedPolicySuccess Z obs lab t s (t i)))

theorem namedFinitePrior_policyFloorCover {Γ : B} {Z σ obs lab : bSet B} {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw Γ Z σ μ) (t : I → bSet B)
    (ho : Γ ≤ bSet.is_func obs) (hl : Γ ≤ bSet.is_func lab)
    (hO : NamedLookupsOn Γ Z obs t) (hL : NamedLookupsOn Γ Z lab t)
    (hObs : ∀ i j, Γ ≤ graphAgreementEvent Z obs (t i) (t j) ∈ᴮ σ)
    (hLab : ∀ i j, Γ ≤ graphAgreementEvent Z lab (t i) (t j) ∈ᴮ σ)
    {a c : ℚ} (hac : a < c)
    (hPrior : ∀ π : RationalPrior I, Γ ≤ checkedCut c ⊆ᴮ namedFinitePriorBayesExpectation Z obs lab t μ π) :
    Γ ≤ ⨆ p, namedPolicyFloor Z obs lab t μ a p :=
  namedFinitePrior_mixedFeasible law t ho hl hO hL hObs hLab hac hPrior

#print axioms maximizingPatternPolicy_attains
#print axioms namedPolicySuccess_maximizes_prior
#print axioms namedFinitePrior_mixedFeasible

end A4CH
