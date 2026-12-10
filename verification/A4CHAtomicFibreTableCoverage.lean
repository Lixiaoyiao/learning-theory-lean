import A4CHAtomicFibreSuccessBridge
import A4CHNamedOmegaScoreTable

/-! Actual table-level atomic branch outputs consumed by the
mixed predictor's admissibility and quantitative upper cut. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedRelativeComplement_right_congr {Γ : B} (U : bSet B) {A C : bSet B}
    (h : Γ ≤ A =ᴮ C) : Γ ≤ namedRelativeComplement U A =ᴮ namedRelativeComplement U C := by
  have step (A C : bSet B) (h : Γ ≤ A =ᴮ C) :
      Γ ≤ namedRelativeComplement U A ⊆ᴮ namedRelativeComplement U C := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedRelativeComplement_mem,namedRelativeComplement_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_right)).trans
        (bSet.B_ext_neg (h := bSet.B_ext_mem_right) A C))
  exact bSet.subset_ext (step A C h) (step C A (bSet.bv_symm h))

/-- The local selector table is consulted at the actual observed label
tuple. Its genuine test success and null-miss guarantees hold for the
literal lifted learner. -/
theorem namedAtomicFibreTable_literal_coverage {Γ : B} (d : ModelRiskCutNames B)
    (t H : (omegaOne : bSet B).type → bSet B) (At T N : bSet B)
    (hTable : Γ ≤ bSet.is_function (bSet.prod At d.obsCarrier) (bSet.functions d.testing d.labelCarrier) T)
    (hObs : Γ ≤ bSet.is_func d.obsGraph)
    (hNulls : Γ ≤ N ⊆ᴮ d.testComplete)
    (hConst : ∀ i s, Γ ⊓ (s ∈ᴮ d.training) ≤ ⨆ a : bSet B, (a ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d (t i) s a)
    (hLocal : ∀ (s a f : bSet B) (i : (omegaOne : bSet B).type),
      (Γ ⊓ (bSet.pair (bSet.pair s a) f ∈ᴮ T)) ⊓ atomicFibreObservation d (t i) s a ≤
        ((namedFibreRuleSuccess d (t i) s f ∈ᴮ d.testComplete) ⊓
          (namedRelativeComplement (namedRelationSection d.testing (H i) s)
            (namedFibreRuleSuccess d (t i) s f) ∈ᴮ N))) :
    let G := namedAtomicFiberLift (modelDecisionDomain d) d.labelCarrier T
    ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
      ((namedModelSuccessSection d G (t i) s ∈ᴮ d.testComplete) ⊓
        ⨆ F : bSet B, (F ∈ᴮ N) ⊓ ((F ∈ᴮ d.testComplete) ⊓
          (namedRelativeComplement (namedRelationSection d.testing (H i) s)
            (namedModelSuccessSection d G (t i) s) ⊆ᴮ F))) := by
  let G := namedAtomicFiberLift (modelDecisionDomain d) d.labelCarrier T
  dsimp only
  intro i s
  let D := (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At)
  have hD : D ≤ Γ := inf_le_left.trans inf_le_left
  have hS : D ≤ s ∈ᴮ d.training := inf_le_left.trans inf_le_right
  have hA : D ≤ ⨆ a : bSet B, (a ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d (t i) s a :=
    inf_le_left.trans (hConst i s)
  refine (le_inf le_rfl hA).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro a
  let Δ := D ⊓ ((a ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d (t i) s a)
  have hΔ : Δ ≤ Γ := inf_le_left.trans hD
  have hAt : Δ ≤ s ∈ᴮ At := inf_le_left.trans inf_le_right
  have ha : Δ ≤ a ∈ᴮ d.obsCarrier := inf_le_right.trans inf_le_left
  have hRow : Δ ≤ atomicFibreObservation d (t i) s a := inf_le_right.trans inf_le_right
  have hT : Δ ≤ ⨆ f : bSet B, (f ∈ᴮ bSet.functions d.testing d.labelCarrier) ⊓
      (bSet.pair (bSet.pair s a) f ∈ᴮ T) :=
    (le_inf (hΔ.trans ((hTable.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ (bSet.pair s a))))
      (bSet.prod_mem hAt ha)).trans bv_imp_elim
  refine (le_inf le_rfl hT).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro f
  let Θ := Δ ⊓ ((f ∈ᴮ bSet.functions d.testing d.labelCarrier) ⊓ (bSet.pair (bSet.pair s a) f ∈ᴮ T))
  have hΘ : Θ ≤ Γ := inf_le_left.trans hΔ
  have hf : Θ ≤ bSet.pair (bSet.pair s a) f ∈ᴮ T := inf_le_right.trans inf_le_right
  have hTyped : Θ ≤ bSet.is_func T := hΘ.trans (hTable.trans (inf_le_left.trans inf_le_left))
  have he := namedAtomicFiberLift_success_eq d T (t i) s a f hTyped (hΘ.trans hObs)
    (inf_le_left.trans (inf_le_left.trans hS)) (inf_le_left.trans ha) (inf_le_left.trans hRow) hf
  have hL := (le_inf (le_inf hΘ hf) (inf_le_left.trans hRow)).trans (hLocal s a f i)
  refine le_inf (bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (hL.trans inf_le_left)) ?_
  let F := namedRelativeComplement (namedRelationSection d.testing (H i) s) (namedFibreRuleSuccess d (t i) s f)
  have hF : Θ ≤ F ∈ᴮ N := hL.trans inf_le_right
  exact le_iSup_of_le F (le_inf hF (le_inf
    (bSet.mem_of_mem_subset (hΘ.trans hNulls) hF)
    (bSet.bv_rw'' (ϕ := fun A => A ⊆ᴮ F) (bSet.bv_symm (namedRelativeComplement_right_congr _ he))
      bSet.subset_self bSet.B_ext_subset_left)))

#print axioms namedAtomicFibreTable_literal_coverage

end A4CH
