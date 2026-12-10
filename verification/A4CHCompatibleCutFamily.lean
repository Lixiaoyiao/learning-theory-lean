import A4CHGuardedCutFeasibility
import A4CHNamedPolicyChargeCompatibility

/-! Finite constraints for simultaneous targetwise score charges.
Each event identity or label constraint is enforced locally in the
Boolean algebra, including on a proper subcondition of the model. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev ScoreEvent (Γ : B) (σ : bSet B) := {U : bSet B // Γ ≤ U ∈ᴮ σ}

inductive ScoreCoordinate (T E : Type*) where
  | charge (t : T) (U : E)
  | law (U : E)
  | threshold

inductive ScorePinnedCoordinate (T E : Type*) where
  | law (U : E)
  | zero (t : T) (U : E)
  | threshold

variable {T : Type}

def scoreCutSpec {Γ : B} {Z σ : bSet B} (obs lab : bSet B)
    (t : T → bSet B) (μ : bSet B → bSet B) (a : ℚ) :
    GuardedCutSpec (ScoreCoordinate T (ScoreEvent Γ σ)) (ScorePinnedCoordinate T (ScoreEvent Γ σ)) B where
  compareAt
    | .charge _ U, .law V => U.val =ᴮ V.val
    | .charge i U, .charge j V =>
        (U.val =ᴮ V.val) ⊓ (if i = j then ⊤ else namedAgreementOn obs lab U.val (t i) (t j) false)
    | .threshold, .charge _ U => U.val =ᴮ Z
    | _, _ => ⊥
  addAt
    | .charge i U, .charge j V, .charge k W =>
        if i = j ∧ i = k then namedDisjointValue U.val V.val ⊓ (namedUnion₂ U.val V.val =ᴮ W.val) else ⊥
    | _, _, _ => ⊥
  addBelowAt
    | .charge i U, .charge j V, .law W =>
        ((U.val =ᴮ V.val) ⊓ (U.val =ᴮ W.val)) ⊓ namedAgreementOn obs lab U.val (t i) (t j) true
    | _, _, _ => ⊥
  fixedAt
    | .law _ | .threshold => ⊤
    | .zero _ U => U.val =ᴮ ∅
  fixedCoordinate
    | .law U => .law U
    | .threshold => .threshold
    | .zero i U => .charge i U
  fixedValue
    | .law U => μ U.val
    | .threshold => checkedCut a
    | .zero _ _ => checkedCut 0

structure CompatibleScoreFamily {Γ : B} {Z σ : bSet B} (obs lab : bSet B)
    (t : T → bSet B) (μ : bSet B → bSet B) (a : ℚ)
    (ν : T → ScoreEvent Γ σ → bSet B) : Prop where
  typed : ∀ i U, Γ ≤ ν i U ∈ᴮ roundedCutCarrier B
  nonnegative : ∀ i U, Γ ≤ checkedCut 0 ⊆ᴮ ν i U
  dominated : ∀ i U, Γ ≤ ν i U ⊆ᴮ μ U.val
  congr : ∀ i U V, Γ ⊓ (U.val =ᴮ V.val) ≤ ν i U =ᴮ ν i V
  zero : ∀ i U, Γ ⊓ (U.val =ᴮ (∅ : bSet B)) ≤ ν i U =ᴮ checkedCut 0
  add : ∀ i U V W, Γ ⊓ (namedDisjointValue U.val V.val ⊓ (namedUnion₂ U.val V.val =ᴮ W.val)) ≤
    addCut (ν i U) (ν i V) =ᴮ ν i W
  total : ∀ i U, Γ ⊓ (U.val =ᴮ Z) ≤ checkedCut a ⊆ᴮ ν i U
  agree : ∀ i j U, Γ ⊓ namedAgreementOn obs lab U.val (t i) (t j) false ≤ ν i U =ᴮ ν j U
  budget : ∀ i j U, Γ ⊓ namedAgreementOn obs lab U.val (t i) (t j) true ≤
    addCut (ν i U) (ν j U) ⊆ᴮ μ U.val

set_option maxHeartbeats 1500000 in
theorem compatibleScoreFamily_of_guarded {Γ : B} {Z σ obs lab : bSet B}
    (t : T → bSet B) (μ : bSet B → bSet B) (a : ℚ)
    (C : ScoreCoordinate T (ScoreEvent Γ σ) → bSet B)
    (h : GuardedCutSolution (scoreCutSpec (Γ := Γ) (Z := Z) (σ := σ) obs lab t μ a) Γ C) :
    CompatibleScoreFamily (Z := Z) obs lab t μ a (fun i U => C (.charge i U)) := by
  have lawEq (U : ScoreEvent Γ σ) : Γ ≤ C (.law U) =ᴮ μ U.val := by
    simpa only [scoreCutSpec,inf_top_eq] using h.fixed (.law U)
  have thresholdEq : Γ ≤ C .threshold =ᴮ checkedCut a := by
    simpa only [scoreCutSpec,inf_top_eq] using h.fixed (.threshold)
  refine ⟨fun i U => h.typed _,fun i U => h.nonnegative _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i U
    have same : (U.val =ᴮ U.val) = ⊤ := top_le_iff.mp bSet.bv_refl
    have h0 : Γ ≤ C (.charge i U) ⊆ᴮ C (.law U) := by
      simpa only [scoreCutSpec,same,inf_top_eq] using h.compare (.charge i U) (.law U)
    exact bSet.bv_rw'' (lawEq U) h0 bSet.B_ext_subset_right
  · intro i U V
    have step (U V : ScoreEvent Γ σ) : Γ ⊓ (U.val =ᴮ V.val) ≤ C (.charge i U) ⊆ᴮ C (.charge i V) := by
      simpa [scoreCutSpec] using h.compare (.charge i U) (.charge i V)
    exact bSet.subset_ext (step U V) ((inf_le_inf_left _ (bSet.bv_symm le_rfl)).trans (step V U))
  · intro i U
    exact h.fixed (.zero i U)
  · intro i U V W
    simpa only [scoreCutSpec,and_self,if_pos rfl] using h.add (.charge i U) (.charge i V) (.charge i W)
  · intro i U
    have h1 : Γ ⊓ (U.val =ᴮ Z) ≤ C .threshold ⊆ᴮ C (.charge i U) := h.compare .threshold (.charge i U)
    exact bSet.bv_rw'' (inf_le_left.trans thresholdEq) h1 bSet.B_ext_subset_left
  · intro i j U
    by_cases hij : i = j
    · subst j
      exact bSet.bv_refl
    · have same : (U.val =ᴮ U.val) = ⊤ := top_le_iff.mp bSet.bv_refl
      have step (i j : T) (hij : i ≠ j) : Γ ⊓ namedAgreementOn obs lab U.val (t i) (t j) false ≤
          C (.charge i U) ⊆ᴮ C (.charge j U) := by
        simpa only [scoreCutSpec,if_neg hij,same,top_inf_eq] using h.compare (.charge i U) (.charge j U)
      apply bSet.subset_ext (step i j hij)
      have he : namedAgreementOn obs lab U.val (t i) (t j) false = namedAgreementOn obs lab U.val (t j) (t i) false := by
        unfold namedAgreementOn
        exact iInf_congr (fun z => by
          rw [graphAgreementValue_symm obs (t i) (t j),graphAgreementValue_symm lab (t i) (t j)])
      exact (congrArg (Γ ⊓ ·) he).le.trans (step j i (Ne.symm hij))
  · intro i j U
    have same : (U.val =ᴮ U.val) = ⊤ := top_le_iff.mp bSet.bv_refl
    have hs : Γ ⊓ namedAgreementOn obs lab U.val (t i) (t j) true ≤
        addCut (C (.charge i U)) (C (.charge j U)) ⊆ᴮ C (.law U) := by
      simpa only [scoreCutSpec,same,top_inf_eq] using h.addBelow (.charge i U) (.charge j U) (.law U)
    exact bSet.bv_rw'' (inf_le_left.trans (lawEq U)) hs bSet.B_ext_subset_right

def scoreTestTarget {E : Type*} : GuardedCutTest (ScoreCoordinate T E) (ScorePinnedCoordinate T E) → Option T
  | .basic (.compare .threshold (.charge t _) _ _) => some t
  | _ => none

#print axioms compatibleScoreFamily_of_guarded

end A4CH
