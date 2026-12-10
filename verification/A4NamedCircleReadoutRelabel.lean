import A4NamedCircleFunctionalTargets
import A4NamedCircleObservations
import A4NamedCircleProbabilityIID
import A4CHNamedTrainingObservation

/-! The marked-circle experiment has the same actual readouts after
currying its target tags and recoding the finite training records. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem circleTupleName_eq_atomicTupleName {I : Type} (n : ℕ) (a : Fin n → Name I) :
    circleTupleName n a = atomicTupleName n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bSet.pair (a 0) (circleTupleName n (a ∘ Fin.succ)) =
      bSet.pair (a 0) (atomicTupleName n (a ∘ Fin.succ))
    rw [ih]

set_option maxHeartbeats 1400000 in
/-- The same transcript has the same named observation membership.
The original nested arrays are recoded as finite function graphs. -/
theorem markedCircleSingleObservationReadout_relabel {I : Type} {Γ : B I} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (n : ℕ) (t x : Name I)
    (a b : Fin n → Name I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T)
    (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I)
    (ha : ∀ j, Γ ≤ a j ∈ᴮ markedCircleInputCarrier I)
    (hb : ∀ j, Γ ≤ b j ∈ᴮ markedCircleLabelCarrier I) :
    Γ ⊓ (bSet.pair (bSet.pair t (bSet.pair (circleTupleName n a) x)) (circleTupleName n b)
      ∈ᴮ markedCircleObservationGraph T n) =
    Γ ⊓ (bSet.pair (bSet.pair (markedCircleTargetFunction T t) (bSet.pair (namedTrainingArrayGraph a) x))
      (namedTrainingArrayGraph b) ∈ᴮ
      namedJointObservationGraph n (markedCircleFunctionalTargets T) (markedCircleInputCarrier I) (markedCircleLabelCarrier I)) := by
  let X := markedCircleInputCarrier I
  let Y := markedCircleLabelCarrier I
  let H := markedCircleFunctionalTargets T
  let f := markedCircleTargetFunction T t
  let S := namedIidTrainingTuple X n
  let A := namedIidTrainingTuple Y n
  let O := namedTrainingObservationGraph n H X Y
  let Ω := namedJointObservationGraph n H X Y
  let s := namedTrainingArrayGraph a
  let z := namedTrainingArrayGraph b
  let p := bSet.pair (bSet.pair t (bSet.pair (circleTupleName n a) x)) (circleTupleName n b) ∈ᴮ markedCircleObservationGraph T n
  let q := bSet.pair (bSet.pair f (bSet.pair s x)) z ∈ᴮ Ω
  have hf : Γ ≤ f ∈ᴮ H := markedCircleTargetFunction_mem T t hT ht
  have hS : Γ ≤ s ∈ᴮ S := namedTrainingArrayGraph_typed a ha
  have hA : Γ ≤ z ∈ᴮ A := namedTrainingArrayGraph_typed b hb
  have hEmpty : Γ ≤ (∅ : Name I) ∈ᴮ circleTupleCarrier X 0 := bSet.mem_singleton_of_eq bSet.bv_refl
  have hF : Γ ≤ bSet.is_function X Y f := bSet.mem_functions_iff.mp
    (bSet.mem_of_mem_subset (markedCircleFunctionalTargets_subset T) hf)
  change Γ ⊓ p = Γ ⊓ q
  apply le_antisymm
  · let D := Γ ⊓ p
    have hD : D ≤ Γ := inf_le_left
    have hOld (j : Fin n) := markedCircleObservationGraph_components T n t x a b
      (inf_le_right : D ≤ p) j
    have hApp (j : Fin n) : D ≤ bSet.pair (a j) (b j) ∈ᴮ f :=
      ((le_inf le_rfl (hOld j)).trans_eq (markedCircleTargetFunction_eval T (circleTupleCarrier X 0) t ∅
        (a j) (b j) (hD.trans ht) (hD.trans hEmpty) (hD.trans (ha j)) (hD.trans (hb j))).symm).trans inf_le_right
    refine le_inf hD ?_
    change D ≤ bSet.pair (bSet.pair f (bSet.pair s x)) z ∈ᴮ namedJointObservationGraph n H X Y
    rw [namedJointObservationGraph,namedJointReadoutGraph_lookup]
    exact le_inf (le_inf (bSet.prod_mem (hD.trans hf) (bSet.prod_mem (hD.trans hS) (hD.trans hx))) (hD.trans hA))
      (namedTrainingObservationGraph_evaluates n H X Y f s a b (hD.trans hf) (hD.trans hS)
        bSet.bv_refl (fun j => hD.trans (hb j)) hApp)
  · let D := Γ ⊓ q
    have hD : D ≤ Γ := inf_le_left
    have hNew : D ≤ bSet.pair (bSet.pair f (bSet.pair s x)) z ∈ᴮ Ω := inf_le_right
    change D ≤ bSet.pair (bSet.pair f (bSet.pair s x)) z ∈ᴮ namedJointObservationGraph n H X Y at hNew
    rw [namedJointObservationGraph,namedJointReadoutGraph_lookup] at hNew
    have hc (j : Fin n) : ∃ c : Name I, (D ≤ c ∈ᴮ Y) ∧ D ≤ bSet.pair (a j) c ∈ᴮ f :=
      namedFunction_value_exists (hD.trans hF) (hD.trans (ha j))
    choose c hc hcEq using hc
    have hKnown : D ≤ bSet.pair (bSet.pair f s) (namedTrainingArrayGraph c) ∈ᴮ O :=
      namedTrainingObservationGraph_evaluates n H X Y f s a c (hD.trans hf) (hD.trans hS) bSet.bv_refl hc hcEq
    have hFun : D ≤ bSet.is_func O := (namedTrainingObservationGraph_is_function n H X Y
      (markedCircleFunctionalTargets_subset T)).trans (inf_le_left.trans inf_le_left)
    have hPair : D ≤ namedTrainingArrayGraph b =ᴮ namedTrainingArrayGraph c :=
      bSet.eq_of_is_func_of_eq hFun bSet.bv_refl (hNew.trans inf_le_right) hKnown
    have hApp (j : Fin n) : D ≤ bSet.pair (a j) (b j) ∈ᴮ f :=
      bSet.mem_congr (bSet.pair_congr bSet.bv_refl
        (bSet.bv_symm (hPair.trans (namedTrainingArrayGraph_component_eq b c j)))) bSet.bv_refl (hcEq j)
    have hOld (j : Fin n) : D ≤ bSet.pair (bSet.pair t (bSet.pair ∅ (a j))) (b j)
        ∈ᴮ markedCircleLabelGraph T (circleTupleCarrier X 0) :=
      ((le_inf le_rfl (hApp j)).trans_eq (markedCircleTargetFunction_eval T (circleTupleCarrier X 0) t ∅
        (a j) (b j) (hD.trans ht) (hD.trans hEmpty) (hD.trans (ha j)) (hD.trans (hb j)))).trans inf_le_right
    exact le_inf hD (markedCircleObservationGraph_of_components T n t x a b
      (hD.trans ht) (hD.trans hx) (fun j => hD.trans (ha j)) (fun j => hD.trans (hb j)) hOld)

/-- The true test label is unchanged when the target and training
record are recoded. The label remains the original named label. -/
theorem markedCircleSingleLabelReadout_relabel {I : Type} {Γ : B I} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (n : ℕ) (t x y : Name I)
    (a : Fin n → Name I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T)
    (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I) (hy : Γ ≤ y ∈ᴮ markedCircleLabelCarrier I)
    (ha : ∀ j, Γ ≤ a j ∈ᴮ markedCircleInputCarrier I) :
    Γ ⊓ (bSet.pair (bSet.pair t (bSet.pair (circleTupleName n a) x)) y
      ∈ᴮ markedCircleLabelGraph T (markedCircleIIDCarrier I n)) =
    Γ ⊓ (bSet.pair (bSet.pair (markedCircleTargetFunction T t) (bSet.pair (namedTrainingArrayGraph a) x)) y
      ∈ᴮ namedJointLabelGraph (markedCircleFunctionalTargets T) (namedIidTrainingTuple (markedCircleInputCarrier I) n)
        (markedCircleInputCarrier I) (markedCircleLabelCarrier I)) := by
  let X := markedCircleInputCarrier I
  let Y := markedCircleLabelCarrier I
  let H := markedCircleFunctionalTargets T
  let S := namedIidTrainingTuple X n
  let C := markedCircleIIDCarrier I n
  let s := namedTrainingArrayGraph a
  let f := markedCircleTargetFunction T t
  let p := bSet.pair (bSet.pair t (bSet.pair (circleTupleName n a) x)) y ∈ᴮ markedCircleLabelGraph T C
  let q := bSet.pair (bSet.pair f (bSet.pair s x)) y ∈ᴮ namedJointLabelGraph H S X Y
  have hc : Γ ≤ circleTupleName n a ∈ᴮ C := circleTupleName_mem X n a ha
  have hs : Γ ≤ s ∈ᴮ S := namedTrainingArrayGraph_typed a ha
  have hf : Γ ≤ f ∈ᴮ H := markedCircleTargetFunction_mem T t hT ht
  have he := markedCircleTargetFunction_eval T C t (circleTupleName n a) x y ht hc hx hy
  change Γ ⊓ p = Γ ⊓ q
  apply le_antisymm
  · have hApp : Γ ⊓ p ≤ bSet.pair x y ∈ᴮ f :=
      (he.symm.le : Γ ⊓ p ≤ Γ ⊓ (bSet.pair x y ∈ᴮ f)).trans inf_le_right
    exact le_inf inf_le_left (namedJointLabelGraph_evaluates H S X Y f s x y
      (inf_le_left.trans hf) (inf_le_left.trans hs) (inf_le_left.trans hx) (inf_le_left.trans hy) hApp)
  · have hApp : Γ ⊓ q ≤ bSet.pair x y ∈ᴮ f :=
      inf_le_right.trans (namedJointLabelGraph_test_only H S X Y f s x y)
    exact (le_inf inf_le_left hApp).trans he.le

#print axioms markedCircleSingleObservationReadout_relabel
#print axioms markedCircleSingleLabelReadout_relabel
end A4MarkedCircle
