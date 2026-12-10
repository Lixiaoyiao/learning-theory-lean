import A4MarkedCircleCanonicalProductGeometry
import A4NamedCircleProductTargetBijection
import A4NamedCircleProductReadoutRelabel
import A4RiskStageDecisionKeys

/-! The marked-circle repeated learner pulls back along the actual
training and observation record bijections. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev oldProduct {I : Type} (T : Name I) (n r : ℕ) := markedCircleProductRiskNames T r n
private abbrev newProduct {I : Type} (T : Name I) (n r : ℕ) := (circleCanonicalStageReference T).product n r

private theorem oldProduct_training_eq {I : Type} (T : Name I) (n r : ℕ) :
    (oldProduct T n r).training = namedIidCarrier r (namedIidCarrier n (markedCircleInputCarrier I)) := by
  change circleTupleCarrier (circleTupleCarrier (markedCircleInputCarrier I) n) r = _
  rw [circleTupleCarrier_eq_namedIidCarrier, circleTupleCarrier_eq_namedIidCarrier]

private theorem oldProduct_obsCarrier_eq {I : Type} (T : Name I) (n r : ℕ) :
    (oldProduct T n r).obsCarrier = namedIidCarrier r (namedIidCarrier n (markedCircleLabelCarrier I)) := by
  change circleTupleCarrier (circleTupleCarrier (markedCircleLabelCarrier I) n) r = _
  rw [circleTupleCarrier_eq_namedIidCarrier, circleTupleCarrier_eq_namedIidCarrier]

/-- The correspondence from original to canonical task-major training records. -/
def circleProductRowLink {I : Type} (T : Name I) (n r : ℕ) :
    TrainingRowLink (⊤ : B I) (oldProduct T n r).training (newProduct T n r).training := by
  let X := markedCircleInputCarrier I
  apply trainingRowLink_of_inverse (f := namedTrainingProductRecordMap r n X) (g := namedTrainingProductRecordInverse r n X)
  · rw [oldProduct_training_eq, circleCanonicalProduct_training_eq]
    exact namedTrainingProductRecordMap_is_function r n X
  · rw [oldProduct_training_eq, circleCanonicalProduct_training_eq]
    exact namedTrainingProductRecordInverse_is_function r n X
  · exact namedTrainingProductRecordMap_inverse_lookup r n X

def circleProductDecisionKeys {I : Type} (T : Name I) (n r : ℕ) : Name I :=
  let a := oldProduct T n r
  let b := newProduct T n r
  namedDecisionKeyMap b.training a.training b.testing b.obsCarrier a.obsCarrier
    (namedTrainingProductRecordInverse r n (markedCircleInputCarrier I))
    (namedTrainingProductRecordInverse r n (markedCircleLabelCarrier I))

private theorem circleProductOldTarget_exists {I : Type} (T : Name I) (n r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (u : Name I) :
    let D := u ∈ᴮ (newProduct T n r).targets
    ∃ t : Name I, (D ≤ t ∈ᴮ (oldProduct T n r).targets) ∧
      D ≤ bSet.pair u t ∈ᴮ markedCircleProductTargetInverse T r := by
  have h := markedCircleProductTargetInverse_is_function T r hT
  rw [circleCanonicalProduct_targets_eq]
  exact namedFunction_value_exists (le_top.trans h) le_rfl

/-- Read the corresponding original target from its canonical target on
the full condition where that target is typed. -/
def circleProductOldTarget {I : Type} (T : Name I) (n r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (u : Name I) : Name I :=
  Classical.choose (circleProductOldTarget_exists T n r hT u)

theorem circleProductOldTarget_eval {I : Type} {D : B I} (T : Name I) (n r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (u : Name I) (hu : D ≤ u ∈ᴮ (newProduct T n r).targets) :
    let t := circleProductOldTarget T n r hT u
    (D ≤ t ∈ᴮ (oldProduct T n r).targets) ∧ D ≤ bSet.pair t u ∈ᴮ markedCircleProductTargetMap T r := by
  have h := Classical.choose_spec (circleProductOldTarget_exists T n r hT u)
  exact ⟨hu.trans h.1, (hu.trans h.2).trans_eq (markedCircleProductTargetMap_inverse_lookup T r hT _ _).symm⟩

private theorem circleProductRecordName_exists {I : Type} {D : B I} (X : Name I) (r n : ℕ) (s : Name I)
    (hs : D ≤ s ∈ᴮ circleTupleCarrier (circleTupleCarrier X n) r) :
    ∃ a : Fin r → Fin n → Name I, (∀ i j, D ≤ a i j ∈ᴮ X) ∧
      D ≤ s =ᴮ circleTupleName r (fun i => circleTupleName n (a i)) := by
  obtain ⟨v,hv,hm⟩ := circleTupleName_exists _ r s hs
  have he (i : Fin r) := circleTupleName_exists X n (v i) (hm i)
  choose a ha hA using he
  exact ⟨a,hA,bSet.bv_trans hv (circleTupleName_congr r v _ ha)⟩

private theorem circleProductCanonicalRecord_mem {I : Type} {D : B I} (X : Name I) (r n : ℕ)
    (a : Fin r → Fin n → Name I) (ha : ∀ i j, D ≤ a i j ∈ᴮ X) :
    D ≤ atomicTupleName r (fun i => namedTrainingArrayGraph (a i)) ∈ᴮ
      namedIidCarrier r (namedIidTrainingTuple X n) :=
  (le_iInf (fun i => namedTrainingArrayGraph_typed (a i) (ha i))).trans_eq
    (namedIidCylinder_mem_tuple r _ _).symm

set_option maxHeartbeats 3600000 in
theorem circleProductDecisionKeyConversion {I : Type} (T : Name I) (n r : ℕ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    StageDecisionKeyConversion (⊤ : B I) (oldProduct T n r) (newProduct T n r)
      (circleProductRowLink T n r) (circleProductOldTarget T n r hT) (circleProductDecisionKeys T n r) := by
  let X := markedCircleInputCarrier I
  let Y := markedCircleLabelCarrier I
  let H := markedCircleFunctionalTargets T
  let S := namedIidTrainingTuple X n
  let a := oldProduct T n r
  let b := newProduct T n r
  have hTrainMap : (⊤ : B I) ≤ bSet.is_function b.training a.training (namedTrainingProductRecordInverse r n X) := by
    rw [circleCanonicalProduct_training_eq, oldProduct_training_eq]
    exact namedTrainingProductRecordInverse_is_function r n X
  have hObsMap : (⊤ : B I) ≤ bSet.is_function b.obsCarrier a.obsCarrier (namedTrainingProductRecordInverse r n Y) := by
    rw [circleCanonicalProduct_obsCarrier_eq, oldProduct_obsCarrier_eq]
    exact namedTrainingProductRecordInverse_is_function r n Y
  have hKeys : (⊤ : B I) ≤ bSet.is_func' (decisionCarrier b.training b.testing b.obsCarrier)
      (decisionCarrier a.training a.testing a.obsCarrier) (circleProductDecisionKeys T n r) := by
    have hTest : b.testing = a.testing := circleCanonicalProduct_testing_eq T n r
    rw [← hTest]
    exact (namedDecisionKeyMap_is_function (X := b.testing) hTrainMap hObsMap).trans inf_le_left
  have hO := markedCircleProductRiskNames_observations T r n hT
  have hY := markedCircleProductRiskNames_labels T r n hT
  refine ⟨hKeys,?_,(circleCanonicalProduct_labelCarrier_eq T n r).symm,
    hO.trans (inf_le_left.trans inf_le_left),?_,hY.trans (inf_le_left.trans inf_le_left),?_,?_⟩
  · rw [circleCanonicalProduct_testing_eq]
    exact bSet.bv_refl
  · rw [circleCanonicalProduct_obsGraph_eq]
    exact (namedSplitProductReadoutGraph_is_function r H S X (namedIidTrainingTuple Y n) _
      (namedJointObservationGraph_is_function n H X Y (markedCircleFunctionalTargets_subset T))).trans
      (inf_le_left.trans inf_le_left)
  · rw [circleCanonicalProduct_labelGraph_eq]
    exact (namedSplitProductReadoutGraph_is_function r H S X Y _
      (namedJointLabelGraph_is_function H S X Y (markedCircleFunctionalTargets_subset T))).trans
      (inf_le_left.trans inf_le_left)
  · intro D s s' u x hD hs hs' hr hu hx
    change D ≤ bSet.pair s s' ∈ᴮ namedTrainingProductRecordMap r n X at hr
    let t := circleProductOldTarget T n r hT u
    obtain ⟨ht,htu⟩ := circleProductOldTarget_eval T n r hT u hu
    obtain ⟨tags,eT,hTags⟩ := circleTupleName_exists (markedCircleTargetCarrier T) r t ht
    have hTagged := markedCircleProductTargetMap_evaluates T r hT tags hTags
    have eu : D ≤ u =ᴮ markedCircleProductTargetFunction T r tags :=
      bSet.eq_of_is_func_of_eq ((hD.trans (markedCircleProductTargetMap_is_function T r hT)).trans
        (inf_le_left.trans inf_le_left)) eT htu hTagged
    obtain ⟨inputs,hInputs,eS⟩ := circleProductRecordName_exists X r n s hs
    obtain ⟨test,eX,hX⟩ := circleTupleName_exists X r x hx
    have eR : D ≤ s' =ᴮ atomicTupleName r (fun i => namedTrainingArrayGraph (inputs i)) := by
      have hV := namedTrainingProductRecordMap_evaluates r n X inputs hInputs
      simp only [circleTupleName_eq_atomicTupleName] at eS
      exact bSet.eq_of_is_func_of_eq
        ((hD.trans (namedTrainingProductRecordMap_is_function r n X)).trans (inf_le_left.trans inf_le_left))
        eS hr hV
    have hSource : D ≤ bSet.pair t (bSet.pair s x) ∈ᴮ bSet.prod a.targets (bSet.prod a.training a.testing) :=
      bSet.prod_mem ht (bSet.prod_mem hs hx)
    obtain ⟨z,hz,hZ⟩ := namedFunction_value_exists (hD.trans hO) hSource
    obtain ⟨y,hy,hLabel⟩ := namedFunction_value_exists (hD.trans hY) hSource
    obtain ⟨obs,hObs,eZ⟩ := circleProductRecordName_exists Y r n z hz
    obtain ⟨labels,eY,hLabels⟩ := circleTupleName_exists Y r y hy
    let z' := atomicTupleName r (fun i => namedTrainingArrayGraph (obs i))
    have hz' : D ≤ z' ∈ᴮ b.obsCarrier := by
      rw [circleCanonicalProduct_obsCarrier_eq]
      exact circleProductCanonicalRecord_mem Y r n obs hObs
    have hy' : D ≤ y ∈ᴮ b.labelCarrier := by rwa [circleCanonicalProduct_labelCarrier_eq]
    have hObsOld := bSet.mem_congr
      (bSet.pair_congr (bSet.pair_congr eT (bSet.pair_congr eS eX)) eZ) bSet.bv_refl hZ
    have hLabelOld := bSet.mem_congr
      (bSet.pair_congr (bSet.pair_congr eT (bSet.pair_congr eS eX)) eY) bSet.bv_refl hLabel
    have hObsNew := ((le_inf le_rfl hObsOld).trans_eq
      (markedCircleProductObservationReadout_relabel T hT r n tags test inputs obs hTags hX hInputs hObs)).trans inf_le_right
    have hLabelNew := ((le_inf le_rfl hLabelOld).trans_eq
      (markedCircleProductLabelReadout_relabel T hT r n tags test labels inputs hTags hX hLabels hInputs)).trans inf_le_right
    have eX' : D ≤ x =ᴮ atomicTupleName r test := by simpa only [circleTupleName_eq_atomicTupleName] using eX
    have eY' : D ≤ y =ᴮ atomicTupleName r labels := by simpa only [circleTupleName_eq_atomicTupleName] using eY
    have hObsBack : D ≤ bSet.pair z' z ∈ᴮ namedTrainingProductRecordInverse r n Y := by
      have hEval := namedTrainingProductRecordInverse_evaluates r n Y obs hObs
      simp only [circleTupleName_eq_atomicTupleName] at eZ
      exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm eZ)) bSet.bv_refl hEval
    have hTrainBack := hr.trans_eq (namedTrainingProductRecordMap_inverse_lookup r n X s s')
    have hx' : D ≤ x ∈ᴮ b.testing := by rwa [circleCanonicalProduct_testing_eq]
    refine ⟨z,z',y,hz,hz',hy,hy',hZ,?_,hLabel,?_,?_⟩
    · rw [circleCanonicalProduct_obsGraph_eq]
      exact bSet.mem_congr (bSet.pair_congr
        (bSet.pair_congr (bSet.bv_symm eu) (bSet.pair_congr (bSet.bv_symm eR) (bSet.bv_symm eX')))
        bSet.bv_refl) bSet.bv_refl hObsNew
    · rw [circleCanonicalProduct_labelGraph_eq]
      exact bSet.mem_congr (bSet.pair_congr
        (bSet.pair_congr (bSet.bv_symm eu) (bSet.pair_congr (bSet.bv_symm eR) (bSet.bv_symm eX')))
        (bSet.bv_symm eY')) bSet.bv_refl hLabelNew
    · exact namedDecisionKeyMap_evaluates hs' hs hx' hz' hz hTrainBack hObsBack

#print axioms circleProductDecisionKeyConversion

end A4MarkedCircle