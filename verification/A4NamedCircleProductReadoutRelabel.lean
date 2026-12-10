import A4NamedCircleReadoutRelabel
import A4NamedCircleProductProbabilityData
import A4CHNamedSplitProductReadout
import A4CHNamedScoreSup

/-! The recoding of marked-circle readouts commutes with independent
task tuples, for both observation and truth graphs. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1000000 in
/-- On typed coordinates, membership of the full split readout is
equivalent to membership of every individual task readout. -/
theorem namedSplitProductReadoutGraph_rows {Γ : B} (r : ℕ) (T S X Y g : bSet B)
    (t a c v : Fin r → bSet B) (hFun : Γ ≤ bSet.is_function (bSet.prod T (bSet.prod S X)) Y g)
    (ht : ∀ i, Γ ≤ t i ∈ᴮ T) (ha : ∀ i, Γ ≤ a i ∈ᴮ S) (hc : ∀ i, Γ ≤ c i ∈ᴮ X) :
    Γ ⊓ (bSet.pair (bSet.pair (atomicTupleName r t)
      (bSet.pair (atomicTupleName r a) (atomicTupleName r c))) (atomicTupleName r v) ∈ᴮ
      namedSplitProductReadoutGraph r T S X Y g) =
    Γ ⊓ ⨅ i, bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) (v i) ∈ᴮ g := by
  let L (w : Fin r → bSet B) := bSet.pair (bSet.pair (atomicTupleName r t)
    (bSet.pair (atomicTupleName r a) (atomicTupleName r c))) (atomicTupleName r w) ∈ᴮ
    namedSplitProductReadoutGraph r T S X Y g
  let R (w : Fin r → bSet B) (i : Fin r) := bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) (w i) ∈ᴮ g
  change Γ ⊓ L v = Γ ⊓ ⨅ i, R v i
  apply le_antisymm
  · let D := Γ ⊓ L v
    have hD : D ≤ Γ := inf_le_left
    have hEval (i : Fin r) : ∃ y : bSet B, (D ≤ y ∈ᴮ Y) ∧
        D ≤ bSet.pair (bSet.pair (t i) (bSet.pair (a i) (c i))) y ∈ᴮ g :=
      namedFunction_value_exists (hD.trans hFun)
        (bSet.prod_mem (hD.trans (ht i)) (bSet.prod_mem (hD.trans (ha i)) (hD.trans (hc i))))
    choose w hw hW using hEval
    have hOther : D ≤ L w := namedSplitProductReadoutGraph_evaluates r T S X Y g t a c w (hD.trans hFun) hW
    have hGraph := (namedSplitProductReadoutGraph_is_function r T S X Y g hFun).trans
      (inf_le_left.trans inf_le_left)
    have hEq : D ≤ atomicTupleName r v =ᴮ atomicTupleName r w :=
      bSet.eq_of_is_func_of_eq (hD.trans hGraph) bSet.bv_refl (inf_le_right : D ≤ L v) hOther
    refine le_inf hD (le_iInf fun i => ?_)
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl
      (bSet.bv_symm (hEq.trans (atomicTupleName_component_eq_on r v w i)))) bSet.bv_refl (hW i)
  · exact le_inf inf_le_left (namedSplitProductReadoutGraph_evaluates r T S X Y g t a c v
      (inf_le_left.trans hFun) (fun i => inf_le_right.trans (iInf_le _ i)))

#print axioms namedSplitProductReadoutGraph_rows
end A4CH

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

set_option maxHeartbeats 1500000 in
theorem markedCircleProductObservationReadout_relabel {I : Type} {Γ : B I} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (r n : ℕ)
    (t x : Fin r → Name I) (a b : Fin r → Fin n → Name I)
    (ht : ∀ i, Γ ≤ t i ∈ᴮ markedCircleTargetCarrier T)
    (hx : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I)
    (ha : ∀ i j, Γ ≤ a i j ∈ᴮ markedCircleInputCarrier I)
    (hb : ∀ i j, Γ ≤ b i j ∈ᴮ markedCircleLabelCarrier I) :
    let X := markedCircleInputCarrier I
    let Y := markedCircleLabelCarrier I
    let H := markedCircleFunctionalTargets T
    let S := namedIidTrainingTuple X n
    let A := namedIidTrainingTuple Y n
    Γ ⊓ (bSet.pair (bSet.pair (circleTupleName r t)
      (bSet.pair (circleTupleName r (fun i => circleTupleName n (a i))) (circleTupleName r x)))
      (circleTupleName r (fun i => circleTupleName n (b i))) ∈ᴮ markedCircleProductObservationGraph T r n) =
    Γ ⊓ (bSet.pair (bSet.pair (atomicTupleName r (fun i => markedCircleTargetFunction T (t i)))
      (bSet.pair (atomicTupleName r (fun i => namedTrainingArrayGraph (a i))) (atomicTupleName r x)))
      (atomicTupleName r (fun i => namedTrainingArrayGraph (b i))) ∈ᴮ
      namedSplitProductReadoutGraph r H S X A (namedJointObservationGraph n H X Y)) := by
  dsimp only
  rw [markedCircleProductObservationGraph_rows T r n t _ x _
    ht (fun i => circleTupleName_mem _ _ _ (ha i)) hx (fun i => circleTupleName_mem _ _ _ (hb i))]
  rw [namedSplitProductReadoutGraph_rows r _ _ _ _ _ _ _ _ _
    (namedJointObservationGraph_is_function n _ _ _ (markedCircleFunctionalTargets_subset T))
    (fun i => markedCircleTargetFunction_mem T (t i) hT (ht i))
    (fun i => namedTrainingArrayGraph_typed (a i) (ha i)) hx]
  exact inf_iInf_of_local_eq (fun i => markedCircleSingleObservationReadout_relabel T hT n
    (t i) (x i) (a i) (b i) (ht i) (hx i) (ha i) (hb i))

set_option maxHeartbeats 1500000 in
theorem markedCircleProductLabelReadout_relabel {I : Type} {Γ : B I} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (r n : ℕ)
    (t x y : Fin r → Name I) (a : Fin r → Fin n → Name I)
    (ht : ∀ i, Γ ≤ t i ∈ᴮ markedCircleTargetCarrier T)
    (hx : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I)
    (hy : ∀ i, Γ ≤ y i ∈ᴮ markedCircleLabelCarrier I)
    (ha : ∀ i j, Γ ≤ a i j ∈ᴮ markedCircleInputCarrier I) :
    let X := markedCircleInputCarrier I
    let Y := markedCircleLabelCarrier I
    let H := markedCircleFunctionalTargets T
    let S := namedIidTrainingTuple X n
    Γ ⊓ (bSet.pair (bSet.pair (circleTupleName r t)
      (bSet.pair (circleTupleName r (fun i => circleTupleName n (a i))) (circleTupleName r x)))
      (circleTupleName r y) ∈ᴮ markedCircleProductLabelGraph T r n) =
    Γ ⊓ (bSet.pair (bSet.pair (atomicTupleName r (fun i => markedCircleTargetFunction T (t i)))
      (bSet.pair (atomicTupleName r (fun i => namedTrainingArrayGraph (a i))) (atomicTupleName r x)))
      (atomicTupleName r y) ∈ᴮ namedSplitProductReadoutGraph r H S X Y (namedJointLabelGraph H S X Y)) := by
  dsimp only
  rw [markedCircleProductLabelGraph_rows T r n t _ x y ht (fun i => circleTupleName_mem _ _ _ (ha i)) hx hy]
  rw [namedSplitProductReadoutGraph_rows r _ _ _ _ _ _ _ _ _
    (namedJointLabelGraph_is_function _ _ _ _ (markedCircleFunctionalTargets_subset T))
    (fun i => markedCircleTargetFunction_mem T (t i) hT (ht i))
    (fun i => namedTrainingArrayGraph_typed (a i) (ha i)) hx]
  exact inf_iInf_of_local_eq (fun i => markedCircleSingleLabelReadout_relabel T hT n
    (t i) (x i) (y i) (a i) (ht i) (hx i) (hy i) (ha i))

#print axioms markedCircleProductObservationReadout_relabel
#print axioms markedCircleProductLabelReadout_relabel
end A4MarkedCircle
