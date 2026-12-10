import A4MarkedCircleCanonicalExperiment
import A4NamedCircleReadoutRelabel
import A4NamedCircleRiskData
import A4CHNamedTrainingProductRecordBijection
import A4RiskStageDecisionKeys

/-! On actual single-task training records the canonical function-graph
transcript and original nested transcript give the same decision. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

open private markedObservationDomain from A4NamedCircleObservations in
theorem markedCircleObservationGraph_is_func {I : Type} (T : Name I) (n : ℕ) :
    (⊤ : B I) ≤ bSet.is_func (markedCircleObservationGraph T n) := by
  apply le_iInf
  intro k
  apply le_iInf
  intro k'
  apply le_iInf
  intro a
  apply le_iInf
  intro b
  rw [← _root_.deduction,← _root_.deduction]
  let D := ((⊤ : B I) ⊓ ((bSet.pair k a ∈ᴮ markedCircleObservationGraph T n) ⊓
    (bSet.pair k' b ∈ᴮ markedCircleObservationGraph T n))) ⊓ (k =ᴮ k')
  have ha : D ≤ bSet.pair k a ∈ᴮ markedCircleObservationGraph T n := inf_le_left.trans (inf_le_right.trans inf_le_left)
  have hb : D ≤ bSet.pair k b ∈ᴮ markedCircleObservationGraph T n :=
    bSet.mem_congr (bSet.pair_congr (bSet.bv_symm inf_le_right) bSet.bv_refl) bSet.bv_refl
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
  have hk : D ≤ k ∈ᴮ markedObservationDomain T n := bSet.mem_left_of_prod_mem
    (bSet.mem_of_mem_subset bSet.subset.mk_subset ha)
  obtain ⟨t,_,u,hu,hk'⟩ := bSet.mem_prod_iff₂.mp hk
  obtain ⟨s,_,x,_,hu'⟩ := bSet.mem_prod_iff₂.mp hu
  have he := bSet.bv_trans hk' (bSet.pair_congr bSet.bv_refl hu')
  exact markedCircleObservationGraph_unique T n t s x a b
    (bSet.mem_congr (bSet.pair_congr he bSet.bv_refl) bSet.bv_refl ha)
    (bSet.mem_congr (bSet.pair_congr he bSet.bv_refl) bSet.bv_refl hb)

private abbrev singleOld {I : Type} (T : Name I) (n : ℕ) := markedCircleRiskNames T n
private abbrev singleNew {I : Type} (T : Name I) (n : ℕ) := (circleCanonicalStageReference T).single n

/-- From the canonical to the original training record. -/
def circleSingleRowLink {I : Type} (T : Name I) (n : ℕ) :
    TrainingRowLink (⊤ : B I) (singleNew T n).training (singleOld T n).training := by
  let X := markedCircleInputCarrier I
  have hOld : (singleOld T n).training = namedIidCarrier n X := circleTupleCarrier_eq_namedIidCarrier X n
  apply trainingRowLink_of_inverse (f := namedTrainingRecordInverse n X) (g := namedTrainingRecordMap n X)
  · rw [hOld]
    exact namedTrainingRecordInverse_is_function n X
  · rw [hOld]
    exact namedTrainingRecordMap_is_function n X
  · exact fun s s' => (namedTrainingRecordMap_inverse_lookup n X s' s).symm

def circleSingleDecisionKeys {I : Type} (T : Name I) (n : ℕ) : Name I :=
  let a := singleNew T n
  let b := singleOld T n
  namedDecisionKeyMap b.training a.training b.testing b.obsCarrier a.obsCarrier
    (namedTrainingRecordMap n (markedCircleInputCarrier I)) (namedTrainingRecordMap n (markedCircleLabelCarrier I))

set_option maxHeartbeats 2500000 in
theorem circleSingleDecisionKeyConversion {I : Type} (T : Name I) (n : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    StageDecisionKeyConversion (⊤ : B I) (singleNew T n) (singleOld T n)
      (circleSingleRowLink T n) (markedCircleTargetFunction T) (circleSingleDecisionKeys T n) := by
  let X := markedCircleInputCarrier I
  let Y := markedCircleLabelCarrier I
  let H := markedCircleFunctionalTargets T
  let a := singleNew T n
  let b := singleOld T n
  have hTrain : b.training = namedIidCarrier n X := circleTupleCarrier_eq_namedIidCarrier X n
  have hObs : b.obsCarrier = namedIidCarrier n Y := circleTupleCarrier_eq_namedIidCarrier Y n
  have hTrainMap : (⊤ : B I) ≤ bSet.is_function b.training a.training (namedTrainingRecordMap n X) := by
    rw [hTrain]
    exact namedTrainingRecordMap_is_function n X
  have hObsMap : (⊤ : B I) ≤ bSet.is_function b.obsCarrier a.obsCarrier (namedTrainingRecordMap n Y) := by
    rw [hObs]
    exact namedTrainingRecordMap_is_function n Y
  have hKeys := namedDecisionKeyMap_is_function (X := X) hTrainMap hObsMap
  refine ⟨hKeys.trans inf_le_left,bSet.bv_refl,rfl,?_,markedCircleObservationGraph_is_func T n,?_,
    markedCircleLabelGraph_is_func T b.training,?_⟩
  · exact (namedJointObservationGraph_is_function n H X Y (markedCircleFunctionalTargets_subset T)).trans
      (inf_le_left.trans inf_le_left)
  · exact (namedJointLabelGraph_is_function H a.training X Y (markedCircleFunctionalTargets_subset T)).trans
      (inf_le_left.trans inf_le_left)
  · intro D s s' t x hD hs hs' hr ht hx
    change D ≤ bSet.pair s s' ∈ᴮ namedTrainingRecordInverse n X at hr
    have hRecord := hr.trans_eq (namedTrainingRecordMap_inverse_lookup n X s' s).symm
    obtain ⟨u,heu,hu⟩ := circleTupleName_exists X n s' hs'
    have hInput := namedTrainingRecordMap_evaluates n X u hu
    rw [← circleTupleName_eq_atomicTupleName] at hInput
    have he : D ≤ s =ᴮ namedTrainingArrayGraph u := bSet.eq_of_is_func_of_eq
      ((hD.trans hTrainMap).trans (inf_le_left.trans inf_le_left)) heu hRecord hInput
    obtain ⟨z,hz⟩ := bSet.exists_convert
      (markedCircleObservationGraph_total T n hT t s' x ht hs' hx)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
    obtain ⟨v,hev,hv⟩ := circleTupleName_exists Y n z (hz.trans inf_le_left)
    obtain ⟨y,hy⟩ := bSet.exists_convert
      (markedCircleLabelGraph_total T b.training hT t s' x ht hs' hx)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
    have hm : D ≤ bSet.pair z (namedTrainingArrayGraph v) ∈ᴮ namedTrainingRecordMap n Y := by
      have hh := namedTrainingRecordMap_evaluates n Y v hv
      rw [← circleTupleName_eq_atomicTupleName] at hh
      exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hev) bSet.bv_refl) bSet.bv_refl hh
    have hO := bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl
      (bSet.pair_congr heu bSet.bv_refl)) hev) bSet.bv_refl (hz.trans inf_le_right)
    have hN := ((le_inf le_rfl hO).trans_eq
      (markedCircleSingleObservationReadout_relabel T hT n t x u v ht hx hu hv)).trans inf_le_right
    have hY := bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl
      (bSet.pair_congr heu bSet.bv_refl)) bSet.bv_refl) bSet.bv_refl (hy.trans inf_le_right)
    have hL := ((le_inf le_rfl hY).trans_eq
      (markedCircleSingleLabelReadout_relabel T hT n t x y u ht hx (hy.trans inf_le_left) hu)).trans inf_le_right
    have hv' := namedTrainingArrayGraph_typed v hv
    refine ⟨namedTrainingArrayGraph v,z,y,hv',hz.trans inf_le_left,hy.trans inf_le_left,hy.trans inf_le_left,?_,
      hz.trans inf_le_right,?_,hy.trans inf_le_right,?_⟩
    · exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl
        (bSet.pair_congr (bSet.bv_symm he) bSet.bv_refl)) bSet.bv_refl) bSet.bv_refl hN
    · exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl
        (bSet.pair_congr (bSet.bv_symm he) bSet.bv_refl)) bSet.bv_refl) bSet.bv_refl hL
    · exact namedDecisionKeyMap_evaluates hs' hs hx (hz.trans inf_le_left) hv' hRecord hm

#print axioms circleSingleDecisionKeyConversion
end A4MarkedCircle
