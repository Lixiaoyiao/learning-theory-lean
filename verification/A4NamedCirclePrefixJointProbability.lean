import A4NamedCirclePrefixTestProbability
import A4CutComparison

/-! One measured success event for the actual predictor, with both the
physical training and test vectors varying. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4SectionRisk
open MeasureTheory Set Lattice
open scoped bSet Flypitch Cardinal Classical

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 3000000

private abbrev I := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra I
private abbrev Name := RandomRationalName I
private abbrev Sample := I → ℕ → Bool
private abbrev Training (r n : ℕ) := Fin r → Fin n → Input
private abbrev Testing (r : ℕ) := Fin r → Input

def physicalTrainingName {r n : ℕ} (f : Sample → Training r n) (hf : Measurable f) : Name :=
  circleTupleName r fun i => circleTupleName n fun j =>
    namedCircleDatum (fun ω => f ω i j) ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf))

private def testName {r : ℕ} (g : Sample → Testing r) (hg : Measurable g) : Name :=
  circleTupleName r fun i => namedCircleDatum (fun ω => g ω i) ((measurable_pi_apply i).comp hg)

private def truthTag (kind : Bool) : Fin 2 := if kind then 0 else 1

private theorem trueTarget_reading (kind : Bool) (p : Sample → G) (hp : Measurable p) :
    (⊤ : B) ≤ namedCircleDatum (fun ω => (truthTag kind,p ω)) (measurable_const.prodMk hp) =ᴮ
      circleTargetName kind (namedCircleParam p hp) := by
  cases kind
  · exact namedCircleDatum_constantTag (I := I) (1 : Fin 2) p hp
  · exact namedCircleDatum_constantTag (I := I) (0 : Fin 2) p hp

private def physicalRecord {r n : ℕ} (kind : Fin r → Bool) (p : Fin r → Sample → G)
    (i : Fin r) (j : Fin n) (z : Sample × Training r n) : CircleTrainingRecord :=
  (z.2 i j,nativeCircleLabel ((truthTag (kind i),p i z.1),z.2 i j))

private theorem physicalRecord_measurable {r n : ℕ} (kind : Fin r → Bool) (p : Fin r → Sample → G)
    (hp : ∀ i, Measurable (p i)) (i : Fin r) (j : Fin n) :
    Measurable (physicalRecord (n := n) kind p i j) := by
  have hx : Measurable (fun z : Sample × Training r n => z.2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  exact hx.prodMk (nativeCircleLabel_measurable.comp ((measurable_const.prodMk ((hp i).comp measurable_fst)).prodMk hx))

private theorem physicalRecord_value {r n : ℕ} {Γ : B} (T : Name) (kind : Fin r → Bool)
    (p : Fin r → Sample → G) (hp : ∀ i, Measurable (p i))
    (hT : ∀ i, Γ ≤ circleTargetName (kind i) (namedCircleParam (p i) (hp i)) ∈ᴮ markedCircleTargetCarrier T)
    (f : Sample → Training r n) (hf : Measurable f) (i : Fin r) (x : Name)
    (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I) :
    let D (j : Fin n) := measuredCircleRecord (physicalRecord kind p i j ∘ fun ω => (ω,f ω))
      ((physicalRecord_measurable kind p hp i j).comp (measurable_id.prodMk hf))
    Γ ≤ bSet.pair (bSet.pair (circleTargetName (kind i) (namedCircleParam (p i) (hp i)))
      (bSet.pair (circleTupleName n (fun j => (D j).inputName)) x))
      (circleTupleName n (fun j => (D j).outputName)) ∈ᴮ markedCircleObservationGraph T n := by
  intro D
  have hRead := trueTarget_reading (kind i) (p i) (hp i)
  have hTyped := bSet.mem_congr (bSet.bv_symm (le_top.trans hRead)) bSet.bv_refl (hT i)
  have hxj (j : Fin n) : Measurable (fun ω => f ω i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)
  apply markedCircleObservationGraph_of_components T n _ x _ _ (hT i) hx
  · exact fun j => le_top.trans (namedCircleDatum_mem (fun ω => f ω i j) (hxj j))
  · exact fun j => le_top.trans (namedCircleDatum_mem (fun ω => (physicalRecord kind p i j (ω,f ω)).2)
      (measurable_snd.comp ((physicalRecord_measurable kind p hp i j).comp (measurable_id.prodMk hf))))
  · intro j
    have h := markedCircleLabelGraph_measured_value T (circleTupleCarrier (markedCircleInputCarrier I) 0) ∅
      (fun ω => (truthTag (kind i),p i ω)) (fun ω => f ω i j) (measurable_const.prodMk (hp i)) (hxj j)
      hTyped (bSet.mem_singleton_of_eq bSet.bv_refl)
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (le_top.trans hRead) bSet.bv_refl) bSet.bv_refl) bSet.bv_refl h

private def jointSection {r n : ℕ} (T t s : Name) : Name :=
  let d := markedCircleProductRiskNames T r n
  actualSuccessSection (markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r n) d.obsGraph d.labelGraph
    d.obsCarrier d.labelCarrier t s d.testing

/-- The event reads the original graph lookup for every measurable pair of
physical vectors. This includes every branch of the actual predictor. -/
theorem prefixSuccessSection_joint_measured {Γ : B} {r n : ℕ} (T : Name)
    (kind : Fin r → Bool) (p : Fin r → Sample → G) (hp : ∀ i, Measurable (p i))
    (hT : (⊤ : B) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : ∀ i, Γ ≤ circleTargetName (kind i) (namedCircleParam (p i) (hp i)) ∈ᴮ markedCircleTargetCarrier T) :
    let t := circleTupleName r (fun i => circleTargetName (kind i) (namedCircleParam (p i) (hp i)))
    ∃ E : Set ((Sample × Training r n) × Testing r), ∃ hE : MeasurableSet E,
      ∀ (f : Sample → Training r n) (hf : Measurable f) (g : Sample → Testing r) (hg : Measurable g),
        Γ ⊓ (testName g hg ∈ᴮ jointSection (r := r) (n := n) T t (physicalTrainingName f hf)) =
          Γ ⊓ ofSet ((fun ω => ((ω,f ω),g ω)) ⁻¹' E) (hE.preimage ((measurable_id.prodMk hf).prodMk hg)) := by
  let tRow (i : Fin r) := circleTargetName (kind i) (namedCircleParam (p i) (hp i))
  let t := circleTupleName r tRow
  let d := markedCircleProductRiskNames T r n
  let learner := markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r n
  let record := physicalRecord (n := n) kind p
  let mRecord := physicalRecord_measurable (n := n) kind p hp
  have hFit (f : Sample → Training r n) (hf : Measurable f) (i : Fin r) :
      let D (j : Fin n) := measuredCircleRecord (record i j ∘ fun ω => (ω,f ω))
        ((mRecord i j).comp (measurable_id.prodMk hf))
      NamedRecordsFit D (kind i) (namedCircleParam (p i) (hp i)) Γ := by
    intro D
    let x := namedCircleDatum (fun _ : Sample => anchor) measurable_const
    have hX : Γ ≤ x ∈ᴮ markedCircleInputCarrier I := le_top.trans (namedCircleDatum_mem _ _)
    exact namedRecordsFit_of_observation T n D _ _ x (ht i) (le_top.trans (namedCircleParam_mem _ (hp i)))
      (fun j => le_top.trans (namedCircleParam_mem _ (measurable_snd.comp (measurable_fst.comp
        ((mRecord i j).comp (measurable_id.prodMk hf))))))
      (physicalRecord_value T kind p hp ht f hf i x hX)
  choose pred mPred hPred using
    fun i : Fin r => prefixPredictionName_joint_measured kind p hp record mRecord i hFit
  let E := ⋂ i : Fin r, {z : (Sample × Training r n) × Testing r |
    pred i (z.1,z.2 i) = nativeCircleLabel ((truthTag (kind i),p i z.1.1),z.2 i)}
  have hEval (i : Fin r) : Measurable (fun z : (Sample × Training r n) × Testing r => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hE : MeasurableSet E := MeasurableSet.iInter (fun i => measurableSet_eq_fun
    ((mPred i).comp (measurable_fst.prodMk (hEval i)))
    (nativeCircleLabel_measurable.comp ((measurable_const.prodMk ((hp i).comp (measurable_fst.comp measurable_fst))).prodMk (hEval i))))
  refine ⟨E,hE,fun f hf g hg => ?_⟩
  let eval (ω : Sample) := (ω,f ω)
  let mEval := measurable_id.prodMk hf
  let D (i : Fin r) (j : Fin n) := measuredCircleRecord (record i j ∘ eval) ((mRecord i j).comp mEval)
  let inputs (i : Fin r) := circleTupleName n (fun j => (D i j).inputName)
  let obs (i : Fin r) := circleTupleName n (fun j => (D i j).outputName)
  let s := circleTupleName r inputs
  let mG (i : Fin r) := (measurable_pi_apply i).comp hg
  let x (i : Fin r) := namedCircleDatum (fun ω => g ω i) (mG i)
  let yFun (i : Fin r) (ω : Sample) := nativeCircleLabel ((truthTag (kind i),p i ω),g ω i)
  have mY (i : Fin r) : Measurable (yFun i) := nativeCircleLabel_measurable.comp
    ((measurable_const.prodMk (hp i)).prodMk (mG i))
  let y (i : Fin r) := namedCircleDatum (yFun i) (mY i)
  let pFun (i : Fin r) (ω : Sample) := pred i (eval ω,g ω i)
  let mP (i : Fin r) := (mPred i).comp (mEval.prodMk (mG i))
  let predict (i : Fin r) := namedCircleDatum (pFun i) (mP i)
  have hInput (i : Fin r) (j : Fin n) : Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I :=
    le_top.trans (namedCircleDatum_mem (fun ω => f ω i j)
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)))
  have hOutput (i : Fin r) (j : Fin n) : Γ ≤ (D i j).outputName ∈ᴮ markedCircleLabelCarrier I :=
    le_top.trans (namedCircleDatum_mem _ (measurable_snd.comp ((mRecord i j).comp mEval)))
  have hInputs (i : Fin r) : Γ ≤ inputs i ∈ᴮ markedCircleIIDCarrier I n :=
    circleTupleName_mem _ _ _ (hInput i)
  have hOutputs (i : Fin r) : Γ ≤ obs i ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n :=
    circleTupleName_mem _ _ _ (hOutput i)
  have hX (i : Fin r) : Γ ≤ x i ∈ᴮ markedCircleInputCarrier I := le_top.trans (namedCircleDatum_mem _ (mG i))
  have hY (i : Fin r) : Γ ≤ y i ∈ᴮ markedCircleLabelCarrier I := le_top.trans (namedCircleDatum_mem _ (mY i))
  have hObsRows (i : Fin r) := physicalRecord_value T kind p hp ht f hf i (x i) (hX i)
  have hObs : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s (testName g hg))) (circleTupleName r obs) ∈ᴮ d.obsGraph :=
    ((le_inf le_rfl (le_iInf hObsRows)).trans_eq
      (markedCircleProductObservationGraph_rows T r n tRow inputs x obs ht hInputs hX hOutputs).symm).trans inf_le_right
  have hLabelRows (i : Fin r) : Γ ≤ bSet.pair (bSet.pair (tRow i) (bSet.pair (inputs i) (x i))) (y i) ∈ᴮ
      markedCircleLabelGraph T (markedCircleIIDCarrier I n) := by
    have hTarget := le_top.trans (trueTarget_reading (kind i) (p i) (hp i)) (a := Γ)
    have h := markedCircleLabelGraph_measured_value T (markedCircleIIDCarrier I n) (inputs i)
      (fun ω => (truthTag (kind i),p i ω)) (fun ω => g ω i) (measurable_const.prodMk (hp i)) (mG i)
      (bSet.mem_congr (bSet.bv_symm hTarget) bSet.bv_refl (ht i)) (hInputs i)
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr hTarget bSet.bv_refl) bSet.bv_refl) bSet.bv_refl h
  have hTruth : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s (testName g hg))) (circleTupleName r y) ∈ᴮ d.labelGraph :=
    ((le_inf le_rfl (le_iInf hLabelRows)).trans_eq
      (markedCircleProductLabelGraph_rows T r n tRow inputs x y ht hInputs hX hY).symm).trans inf_le_right
  have hPredOut : Γ ≤ circleTupleName r (fun i => prefixPredictionName smallLebesgueCutPrefixRelation D i (x i)) =ᴮ
      circleTupleName r predict := circleTupleName_congr _ _ _ (fun i => hPred i f hf (fun ω => g ω i) (mG i))
  have hPredict := bSet.mem_congr (bSet.pair_congr bSet.bv_refl hPredOut) bSet.bv_refl
    (markedCirclePrefixLearnerGraph_records smallLebesgueCutPrefixRelation D x hInput hOutput hX)
  have hEq := successAtValue_eq_of_graph_values learner d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s
    (testName g hg) (circleTupleName r obs) (circleTupleName r y) (circleTupleName r predict)
    (le_top.trans ((markedCircleProductRiskNames_observations T r n hT).trans (inf_le_left.trans inf_le_left)))
    (le_top.trans ((markedCircleProductRiskNames_labels T r n hT).trans (inf_le_left.trans inf_le_left)))
    (le_top.trans ((markedCirclePrefixLearnerGraph_is_function smallLebesgueCutPrefixRelation r n).trans (inf_le_left.trans inf_le_left)))
    (circleTupleName_mem _ _ _ hOutputs) (circleTupleName_mem _ _ _ hY) hObs hTruth hPredict
  have hTestMem : (testName g hg ∈ᴮ d.testing) = ⊤ :=
    le_antisymm le_top (circleTupleName_mem _ _ _ (fun i => namedCircleDatum_mem _ (mG i)))
  have he : (circleTupleName r predict =ᴮ circleTupleName r y) =
      (ofSet ((fun ω => ((ω,f ω),g ω)) ⁻¹' E) (hE.preimage (mEval.prodMk hg)) : B) := by
    rw [circleTupleName_equality]
    simp_rw [predict,y,namedCircleDatum_equality]
    rw [← ofSet_iInter]
    apply ofSet_congr _ _ _
    ext ω
    simp only [mem_iInter,mem_preimage,E,mem_setOf_eq,pFun,yFun,eval]
  change Γ ⊓ (testName g hg ∈ᴮ actualSuccessSection learner d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing) = _
  rw [actualSuccessSection_mem,hTestMem,top_inf_eq,hEq,he]

#print axioms prefixSuccessSection_joint_measured

/-- The native section mass represents the actual test probability
simultaneously for all physical training readings. -/
theorem prefixProbability_joint_measured {Γ : B} {r n : ℕ} (T : Name)
    (kind : Fin r → Bool) (p : Fin r → Sample → G) (hp : ∀ i, Measurable (p i))
    (hT : (⊤ : B) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : ∀ i, Γ ≤ circleTargetName (kind i) (namedCircleParam (p i) (hp i)) ∈ᴮ markedCircleTargetCarrier T) :
    let t := circleTupleName r (fun i => circleTargetName (kind i) (namedCircleParam (p i) (hp i)))
    let d := markedCircleProductRiskNames T r n
    ∃ u : Sample × Training r n → ℝ, ∃ hu : Measurable u,
      ∀ (f : Sample → Training r n) (hf : Measurable f),
        Γ ≤ sectionProbabilityValue (markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r n)
          d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t (physicalTrainingName f hf) d.testing d.testMeasure
          (measurableRationalCutName (fun ω => u (ω,f ω)) (hu.comp (measurable_id.prodMk hf))) := by
  let t := circleTupleName r (fun i => circleTargetName (kind i) (namedCircleParam (p i) (hp i)))
  let d := markedCircleProductRiskNames T r n
  let rule := markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r n
  let μ := productTestLaw dyadicWeights r
  obtain ⟨E,hE,hRead⟩ := prefixSuccessSection_joint_measured T kind p hp hT ht (n := n)
  let u (z : Sample × Training r n) := μ.real (Prod.mk z ⁻¹' E)
  have hu : Measurable u := (measurable_measure_prodMk_left hE).ennreal_toReal
  refine ⟨u,hu,fun f hf => ?_⟩
  let s := physicalTrainingName f hf
  let U := jointSection (r := r) (n := n) T t s
  let F (z : Sample × Testing r) := ((z.1,f z.1),z.2)
  have hF : Measurable F := (measurable_fst.prodMk (hf.comp measurable_fst)).prodMk measurable_snd
  let E' := F ⁻¹' E
  have hE' := hE.preimage hF
  have hGraph := binaryPushforwardProbabilityGraph_of_native_section (Γ := Γ)
    (markedCircleIIDCarrier I r) (markedCircleIIDDecodeGraph I r) U μ (fairIIDInput r)
    (fairIIDInput_measurePreserving r) E' hE' (le_top.trans bSet.subset.mk_subset) (fun g hg => by
      rw [show (measurableBinaryName g hg ∈ᴮ binaryDecoderPreimage (markedCircleIIDDecodeGraph I r) U) =
        (namedMarkedCircleIIDReading r ⟨g,hg⟩ ∈ᴮ U) from markedCircleIIDPreimage_mem_reading r U ⟨g,hg⟩]
      exact hRead f hf (fairIIDInput r ∘ g) ((fairIIDInput_measurePreserving r).measurable.comp hg))
  rw [sectionProbabilityValue_actualLookup]
  change Γ ≤ bSet.pair U _ ∈ᴮ markedCircleIIDProbabilityGraph I r
  exact hGraph

#print axioms prefixProbability_joint_measured

end A4MarkedCircle
