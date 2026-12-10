import A4NamedCirclePrefixLearnerGraph
import A4NamedCircleProductProbabilityBorel
import A4NamedBinaryNullUnions
import A4ActualSuccessSections

/-! The shared-prefix learner's actual test section has a measurable reading
and a named probability for every typed target and training record. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4SectionRisk
open MeasureTheory Set Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 2100000

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

private def testVectorName {I : Type} {r : ℕ} (f : Sample I → Fin r → Input) (hf : Measurable f) : Name I :=
  circleTupleName r (fun i => namedCircleDatum (fun ω => f ω i) ((measurable_pi_apply i).comp hf))

private def prefixSuccessSection {I : Type} (T orderRel : Name I) (r n : ℕ) (t s : Name I) : Name I :=
  let d := markedCircleProductRiskNames T r n
  actualSuccessSection (markedCirclePrefixLearnerGraph orderRel r n) d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing

private theorem prefixSuccessSection_subset {I : Type} (T orderRel : Name I) (r n : ℕ) (t s : Name I) :
    (⊤ : B I) ≤ prefixSuccessSection T orderRel r n t s ⊆ᴮ markedCircleIIDCarrier I r :=
  bSet.subset.mk_subset

/-- Fixed internal targets and training records yield jointly measurable
success on the test vector. This holds throughout the training domain,
including where the prefix learner falls back or makes an error. -/
theorem prefixSuccessSection_measured {I : Type} {Γ : B I} (T orderRel : Name I) (r n : ℕ) (t s : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : Γ ≤ t ∈ᴮ circleTupleCarrier (markedCircleTargetCarrier T) r)
    (hs : Γ ≤ s ∈ᴮ markedCircleProductTrainCarrier I r n) :
    ∃ E : Set (Sample I × (Fin r → Input)), ∃ hE : MeasurableSet E,
    ∀ (g : Sample I → Fin r → Input) (hg : Measurable g),
      Γ ⊓ (testVectorName g hg ∈ᴮ prefixSuccessSection T orderRel r n t s) =
        Γ ⊓ ofSet ((fun ω => (ω,g ω)) ⁻¹' E) (hE.preimage (measurable_id.prodMk hg)) := by
  let d := markedCircleProductRiskNames T r n
  let learner := markedCirclePrefixLearnerGraph orderRel r n
  obtain ⟨ts,hTup,hTs⟩ := circleTupleName_exists (markedCircleTargetCarrier T) r t ht
  obtain ⟨ss,hSup,hSs⟩ := circleTupleName_exists (markedCircleIIDCarrier I n) r s hs
  let x₀ := namedCircleDatum (fun _ : Sample I => anchor) measurable_const
  have hx₀ : Γ ≤ x₀ ∈ᴮ markedCircleInputCarrier I := le_top.trans (namedCircleDatum_mem _ measurable_const)
  let xs₀ := circleTupleName r (fun _ => x₀)
  let k₀ := bSet.pair t (bSet.pair s xs₀)
  have hk₀ : Γ ≤ k₀ ∈ᴮ bSet.prod d.targets (bSet.prod d.training d.testing) :=
    bSet.prod_mem ht (bSet.prod_mem hs (circleTupleName_mem _ _ _ (fun _ => hx₀)))
  have hObsFunc := markedCircleProductRiskNames_observations T r n hT
  have hTotal := hObsFunc.trans (inf_le_left.trans inf_le_right)
  have hA : Γ ≤ ⨆ a : Name I, (a ∈ᴮ d.obsCarrier) ⊓ (bSet.pair k₀ a ∈ᴮ d.obsGraph) :=
    (le_inf (le_top.trans (hTotal.trans (iInf_le _ k₀))) hk₀).trans bv_imp_elim
  obtain ⟨a,ha⟩ := bSet.exists_convert hA (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  obtain ⟨aa,hAup,hAa⟩ := circleTupleName_exists (circleTupleCarrier (markedCircleLabelCarrier I) n) r a (ha.trans inf_le_left)
  have hData (i : Fin r) := exists_namedCircleRecords n (ss i) (aa i) (hSs i) (hAa i)
  choose D hD using hData
  let inputs := fun i => circleTupleName n (fun j => (D i j).inputName)
  let obs := fun i => circleTupleName n (fun j => (D i j).outputName)
  have hI (i : Fin r) : Γ ≤ inputs i ∈ᴮ markedCircleIIDCarrier I n :=
    bSet.mem_congr (hD i).1 bSet.bv_refl (hSs i)
  have hO (i : Fin r) : Γ ≤ obs i ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n :=
    bSet.mem_congr (hD i).2.1 bSet.bv_refl (hAa i)
  have hInput (i : Fin r) (j : Fin n) : Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I :=
    circleTupleName_component_mem _ n _ (hI i) j
  have hOutput (i : Fin r) (j : Fin n) : Γ ≤ (D i j).outputName ∈ᴮ markedCircleLabelCarrier I :=
    circleTupleName_component_mem _ n _ (hO i) j
  have hS' := bSet.bv_trans hSup (circleTupleName_congr r _ inputs (fun i => (hD i).1))
  have hA' := bSet.bv_trans hAup (circleTupleName_congr r _ obs (fun i => (hD i).2.1))
  have hEdge : Γ ≤ bSet.pair (bSet.pair (circleTupleName r ts) (bSet.pair (circleTupleName r inputs) xs₀))
      (circleTupleName r obs) ∈ᴮ markedCircleProductObservationGraph T r n :=
    bSet.mem_congr (bSet.pair_congr (bSet.pair_congr hTup (bSet.pair_congr hS' bSet.bv_refl)) hA')
      bSet.bv_refl (ha.trans inf_le_right)
  have hObsRows := (le_inf (le_refl Γ) hEdge).trans_eq (markedCircleProductObservationGraph_rows T r n ts inputs (fun _ => x₀) obs
    hTs hI (fun _ => hx₀) hO)
  have hTruthReaders (i : Fin r) := namedCircleTarget_reading T (ts i) hT (hTs i)
  choose truePoint hTruePoint hTrueName using hTruthReaders
  have hPredictReaders (i : Fin r) := prefixPredictionName_measured orderRel D i
    (fun j => ⟨bSet.mem_right_of_prod_mem (hInput i j),bSet.mem_right_of_prod_mem (hOutput i j)⟩)
  choose predict hPredict hPredictName using hPredictReaders
  let E := ⋂ i : Fin r, {z : Sample I × (Fin r → Input) | predict i (z.1,z.2 i) = nativeCircleLabel (truePoint i z.1,z.2 i)}
  have hE : MeasurableSet E := MeasurableSet.iInter (fun i => measurableSet_eq_fun
    ((hPredict i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    (nativeCircleLabel_measurable.comp (((hTruePoint i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))))
  refine ⟨E,hE,fun g hg => ?_⟩
  let x := fun i => namedCircleDatum (fun ω => g ω i) ((measurable_pi_apply i).comp hg)
  let evalPred (i : Fin r) (ω : Sample I) := predict i (ω,g ω i)
  let evalTrue (i : Fin r) (ω : Sample I) := nativeCircleLabel (truePoint i ω,g ω i)
  have hp (i : Fin r) : Measurable (evalPred i) := (hPredict i).comp (measurable_id.prodMk ((measurable_pi_apply i).comp hg))
  have hy (i : Fin r) : Measurable (evalTrue i) := nativeCircleLabel_measurable.comp ((hTruePoint i).prodMk ((measurable_pi_apply i).comp hg))
  let pp := fun i => namedCircleDatum (evalPred i) (hp i)
  let yy := fun i => namedCircleDatum (evalTrue i) (hy i)
  have hX (i : Fin r) : Γ ≤ x i ∈ᴮ markedCircleInputCarrier I := le_top.trans (namedCircleDatum_mem _ _)
  have hY (i : Fin r) : Γ ≤ yy i ∈ᴮ markedCircleLabelCarrier I := le_top.trans (namedCircleDatum_mem _ _)
  have hActualObs : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s (testVectorName g hg))) (circleTupleName r obs) ∈ᴮ d.obsGraph := by
    have h := le_iInf (fun i => markedCircleObservationGraph_changeTest T n (ts i) (inputs i) x₀ (obs i) (x i)
      ((hObsRows.trans inf_le_right).trans (iInf_le _ i)) (hX i))
    have h' := (le_inf (le_refl Γ) h).trans_eq (markedCircleProductObservationGraph_rows T r n ts inputs x obs hTs hI hX hO).symm
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm hTup) (bSet.pair_congr (bSet.bv_symm hS') bSet.bv_refl))
      bSet.bv_refl) bSet.bv_refl (h'.trans inf_le_right)
  have hActualTruth : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s (testVectorName g hg))) (circleTupleName r yy) ∈ᴮ d.labelGraph := by
    have hRow (i : Fin r) : Γ ≤ bSet.pair (bSet.pair (ts i) (bSet.pair (inputs i) (x i))) (yy i) ∈ᴮ
        markedCircleLabelGraph T (markedCircleIIDCarrier I n) := by
      have h := markedCircleLabelGraph_measured_value T (markedCircleIIDCarrier I n) (inputs i) (truePoint i) (fun ω => g ω i)
        (hTruePoint i) ((measurable_pi_apply i).comp hg) (bSet.mem_congr (hTrueName i) bSet.bv_refl (hTs i)) (hI i)
      exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm (hTrueName i)) bSet.bv_refl) bSet.bv_refl)
        bSet.bv_refl h
    have h' := (le_inf (le_refl Γ) (le_iInf hRow)).trans_eq (markedCircleProductLabelGraph_rows T r n ts inputs x yy hTs hI hX hY).symm
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm hTup) (bSet.pair_congr (bSet.bv_symm hS') bSet.bv_refl))
      bSet.bv_refl) bSet.bv_refl (h'.trans inf_le_right)
  have hPredOut : Γ ≤ circleTupleName r (fun i => prefixPredictionName orderRel D i (x i)) =ᴮ circleTupleName r pp :=
    circleTupleName_congr _ _ _ (fun i => hPredictName i (fun ω => g ω i) ((measurable_pi_apply i).comp hg))
  have hActualPred := bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm hS') bSet.bv_refl) bSet.bv_refl) hPredOut)
    bSet.bv_refl (markedCirclePrefixLearnerGraph_records orderRel D x hInput hOutput hX)
  have hEq := successAtValue_eq_of_graph_values learner d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s
    (testVectorName g hg) (circleTupleName r obs) (circleTupleName r yy) (circleTupleName r pp)
    (le_top.trans (hObsFunc.trans (inf_le_left.trans inf_le_left)))
    (le_top.trans ((markedCircleProductRiskNames_labels T r n hT).trans (inf_le_left.trans inf_le_left)))
    (le_top.trans ((markedCirclePrefixLearnerGraph_is_function orderRel r n).trans (inf_le_left.trans inf_le_left)))
    (circleTupleName_mem _ _ _ hO) (circleTupleName_mem _ _ _ hY) hActualObs hActualTruth hActualPred
  have hTestMem : (testVectorName g hg ∈ᴮ d.testing) = ⊤ := le_antisymm le_top (circleTupleName_mem _ _ _ fun i => namedCircleDatum_mem _ _)
  have he : (circleTupleName r pp =ᴮ circleTupleName r yy) =
      (ofSet ((fun ω => (ω,g ω)) ⁻¹' E) (hE.preimage (measurable_id.prodMk hg)) : B I) := by
    rw [circleTupleName_equality]
    simp_rw [pp,yy,namedCircleDatum_equality]
    rw [← ofSet_iInter]
    apply ofSet_congr _ _ _
    ext ω
    simp only [mem_iInter,mem_preimage,E,mem_setOf_eq,evalPred,evalTrue]
  change Γ ⊓ (testVectorName g hg ∈ᴮ actualSuccessSection learner d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing) = _
  rw [actualSuccessSection_mem,hTestMem,top_inf_eq,hEq,he]

#print axioms prefixSuccessSection_measured

/-- The test probability graph contains the exact native success probability
of the prefix learner for every typed target and training tuple. -/
theorem prefixSuccessSection_probability {I : Type} {Γ : B I} (T orderRel : Name I) (r n : ℕ) (t s : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : Γ ≤ t ∈ᴮ circleTupleCarrier (markedCircleTargetCarrier T) r)
    (hs : Γ ≤ s ∈ᴮ markedCircleProductTrainCarrier I r n) :
    ∃ p : Name I, Γ ≤ bSet.pair (prefixSuccessSection T orderRel r n t s) p ∈ᴮ markedCircleIIDProbabilityGraph I r := by
  let U := prefixSuccessSection T orderRel r n t s
  obtain ⟨E,hE,hRead⟩ := prefixSuccessSection_measured T orderRel r n t s hT ht hs
  have hGraph := binaryPushforwardProbabilityGraph_of_native_section (Γ := Γ)
    (markedCircleIIDCarrier I r) (markedCircleIIDDecodeGraph I r) U (Measure.pi fun _ : Fin r => inputLaw dyadicWeights)
    (fairIIDInput r) (fairIIDInput_measurePreserving r) E hE (le_top.trans (prefixSuccessSection_subset T orderRel r n t s)) (fun f hf => by
      rw [show (measurableBinaryName f hf ∈ᴮ binaryDecoderPreimage (markedCircleIIDDecodeGraph I r) U) =
        (namedMarkedCircleIIDReading r ⟨f,hf⟩ ∈ᴮ U) from markedCircleIIDPreimage_mem_reading r U ⟨f,hf⟩]
      exact hRead (fairIIDInput r ∘ f) ((fairIIDInput_measurePreserving r).measurable.comp hf))
  exact ⟨_,hGraph⟩

/-- The prefix learner meets the test-section measurability requirement
throughout the actual training domain. No exceptional training set is needed. -/
theorem prefixSuccessSection_testComplete {I : Type} {Γ : B I} (T orderRel : Name I) (r n : ℕ) (t s : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : Γ ≤ t ∈ᴮ circleTupleCarrier (markedCircleTargetCarrier T) r)
    (hs : Γ ≤ s ∈ᴮ markedCircleProductTrainCarrier I r n) :
    Γ ≤ prefixSuccessSection T orderRel r n t s ∈ᴮ markedCircleIIDCompletedFamily I r := by
  obtain ⟨p,h⟩ := prefixSuccessSection_probability T orderRel r n t s hT ht hs
  rw [markedCircleIIDProbabilityGraph,binaryPushforwardCompletedProbabilityGraph_pair] at h
  exact bSet.mem_left_of_prod_mem (h.trans inf_le_left)

/-- The actual named prefix graph forces the test-section clause of the
paper's admissibility definition at every target. -/
theorem markedCirclePrefixLearnerGraph_sectionAdmissible {I : Type} {Γ : B I} (T orderRel : Name I) (r n : ℕ)
    (t : Name I) (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : Γ ≤ t ∈ᴮ circleTupleCarrier (markedCircleTargetCarrier T) r) :
    let d := markedCircleProductRiskNames T r n
    Γ ≤ sectionAdmissibilityValue (markedCirclePrefixLearnerGraph orderRel r n) d.obsGraph d.labelGraph
      d.obsCarrier d.labelCarrier t d.training d.testing d.trainNull d.testComplete := by
  let d := markedCircleProductRiskNames T r n
  let noSets : Empty → Name I := fun i => Empty.elim i
  let N := namedFamilyUnion noSets
  have hN : Γ ≤ N ∈ᴮ d.trainNull := binaryPushforwardNullFamily_countableUnion _ _ noSets (fun i => Empty.elim i)
  refine le_iSup_of_le N (le_inf hN (le_iInf fun s => ?_))
  rw [← _root_.deduction,← _root_.deduction]
  let E := prefixSuccessSection T orderRel r n t s
  let Δ := (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ
  have hE : Δ ≤ E ∈ᴮ d.testComplete := prefixSuccessSection_testComplete T orderRel r n t s hT
    ((inf_le_left.trans inf_le_left).trans ht) (inf_le_left.trans inf_le_right)
  apply le_iSup_of_le E
  refine le_inf hE ?_
  rw [successSectionValue_eq_actual]
  exact bSet.bv_refl

/-- Pointwise prediction throughout the test carrier forces actual test
probability one in the completed graph, on the original condition. -/
theorem prefixSuccessSection_probability_one {I : Type} {Γ : B I} (T orderRel : Name I) (r n : ℕ) (t s : Name I)
    (h : let d := markedCircleProductRiskNames T r n
      ∀ x : Name I, Γ ⊓ (x ∈ᴮ d.testing) ≤ successAtValue (markedCirclePrefixLearnerGraph orderRel r n)
        d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x) :
    let d := markedCircleProductRiskNames T r n
    Γ ≤ sectionProbabilityValue (markedCirclePrefixLearnerGraph orderRel r n)
      d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure
      (measurableRationalCutName (fun _ : Sample I => (1 : ℝ)) measurable_const) := by
  dsimp only at h ⊢
  let U := prefixSuccessSection T orderRel r n t s
  have hFull (x : Name I) : Γ ⊓ (x ∈ᴮ markedCircleIIDCarrier I r) ≤ x ∈ᴮ U := by
    simp only [U,prefixSuccessSection,actualSuccessSection_mem]
    exact le_inf inf_le_right (h x)
  have hGraph := binaryPushforwardProbabilityGraph_of_native_section (Γ := Γ)
    (markedCircleIIDCarrier I r) (markedCircleIIDDecodeGraph I r) U (Measure.pi fun _ : Fin r => inputLaw dyadicWeights)
    (fairIIDInput r) (fairIIDInput_measurePreserving r) univ MeasurableSet.univ
    (le_top.trans (prefixSuccessSection_subset T orderRel r n t s)) (fun f hf => by
      rw [show (measurableBinaryName f hf ∈ᴮ binaryDecoderPreimage (markedCircleIIDDecodeGraph I r) U) =
        (namedMarkedCircleIIDReading r ⟨f,hf⟩ ∈ᴮ U) from markedCircleIIDPreimage_mem_reading r U ⟨f,hf⟩]
      have hTop : (ofSet ((fun ω => (ω,fairIIDInput r (f ω))) ⁻¹' (univ : Set (Sample I × (Fin r → Input))))
        (MeasurableSet.univ.preimage (measurable_id.prodMk ((fairIIDInput_measurePreserving r).measurable.comp hf))) : B I) = ⊤ :=
        (ofSet_congr preimage_univ _ MeasurableSet.univ).trans ofSet_univ
      rw [hTop,inf_top_eq]
      exact inf_eq_left.mpr ((le_inf le_rfl (le_top.trans (namedMarkedCircleIIDReading_mem r ⟨f,hf⟩))).trans (hFull _)))
  rw [sectionProbabilityValue_actualLookup]
  change Γ ≤ bSet.pair U (measurableRationalCutName (fun _ : Sample I => (1 : ℝ)) measurable_const)
    ∈ᴮ markedCircleIIDProbabilityGraph I r
  let q (ω : Sample I) := (Measure.pi fun _ : Fin r => inputLaw dyadicWeights).real
    (Prod.mk ω ⁻¹' (univ : Set (Sample I × (Fin r → Input))))
  have mq : Measurable q := (measurable_measure_prodMk_left MeasurableSet.univ).ennreal_toReal
  have he : q = (fun _ => (1 : ℝ)) := by funext ω; simp [q,measureReal_def]
  have hp : (⊤ : B I) ≤ measurableRationalCutName q mq =ᴮ
      measurableRationalCutName (fun _ : Sample I => (1 : ℝ)) measurable_const := by
    rw [← ofSet_univ]
    apply A4Probability.measuredCut_eq_of_ae_on
    exact ae_of_all _ (fun ω _ => congrFun he ω)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (le_top.trans hp)) bSet.bv_refl hGraph

#print axioms prefixSuccessSection_probability
#print axioms prefixSuccessSection_testComplete
#print axioms markedCirclePrefixLearnerGraph_sectionAdmissible
#print axioms prefixSuccessSection_probability_one

end A4MarkedCircle
