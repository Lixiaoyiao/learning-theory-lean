import A4NamedCircleRiskData
import A4NamedCircleAmbiguousObservation
import A4CutComparison

/-! A completed test section that misses the marker has mass at most 3/4. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk A4CodedNull
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch ENNReal

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev markerName (I : Type) : Name I :=
  tagged 1 (namedCircleParam (fun _ : Sample I => 0) measurable_const)
private abbrev markerStreams : Set Stream := fairMarkedCircle ⁻¹' {marker}

private theorem markerStreams_measurable : MeasurableSet markerStreams :=
  (measurableSet_singleton marker).preimage fairMarkedCircle_measurePreserving.measurable

private theorem measure_markerStreams : fairBinaryRealMeasure markerStreams = 1/4 := by
  rw [← Measure.map_apply (μ := fairBinaryRealMeasure) fairMarkedCircle_measurePreserving.measurable
    (measurableSet_singleton marker),fairMarkedCircle_measurePreserving.map_eq]
  have hDisj : ordinary ⁻¹' ({marker} : Set Input) = ∅ := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
    intro h
    have he := congrArg Prod.fst h
    simp [ordinary,marker] at he
  have hNe : marker ≠ anchor := by decide
  simp [inputLaw,Measure.dirac_apply' _ (measurableSet_singleton marker),
    Measure.map_apply ordinary_embedding.measurable (measurableSet_singleton marker),hDisj,dyadicWeights]
  exact Pi.single_eq_of_ne hNe.symm _

private theorem measure_markerStreams_compl : fairBinaryRealMeasure markerStreamsᶜ = 3/4 := by
  rw [measure_compl markerStreams_measurable (measure_ne_top fairBinaryRealMeasure _),measure_univ,measure_markerStreams]
  calc
    _ = ENNReal.ofReal (1:ℝ) - ENNReal.ofReal (1/4:ℝ) := by norm_num [ENNReal.ofReal_div_of_pos]
    _ = ENNReal.ofReal (1-1/4:ℝ) := (ENNReal.ofReal_sub _ (by norm_num)).symm
    _ = _ := by norm_num [ENNReal.ofReal_div_of_pos]

theorem dyadicInputLaw_marker_compl : inputLaw dyadicWeights ({marker} : Set Input)ᶜ = 3/4 := by
  rw [← fairMarkedCircle_measurePreserving.map_eq,Measure.map_apply fairMarkedCircle_measurePreserving.measurable
    (measurableSet_singleton marker).compl,preimage_compl]
  exact measure_markerStreams_compl

private theorem namedSection_marker_success_null {I : Type} {Γ : B I} (S N : Name I) (E : SectionData I)
    (hMiss : Γ ≤ (markerName I ∈ᴮ S)ᶜ) (hN : Γ ≤ randomCodedNull N)
    (hOff : Γ ≤ ⨅ y : Name I, (y ∈ᴮ binaryCarrier I) ⟹
      ((y ∈ᴮ N)ᶜ ⟹ bihimp (y ∈ᴮ markedCirclePreimage S) (y ∈ᴮ namedBinarySection E.val E.property))) :
    let F : SectionData I := ⟨E.val ∩ Prod.snd ⁻¹' markerStreams,
      E.property.inter (markerStreams_measurable.preimage measurable_snd)⟩
    Γ ≤ randomCodedNull (namedBinarySection F.val F.property) := by
  let M : SectionData I := ⟨Prod.snd ⁻¹' markerStreams,markerStreams_measurable.preimage measurable_snd⟩
  let F : SectionData I := ⟨E.val ∩ M.val,E.property.inter M.property⟩
  apply randomCodedNull_mono _ hN
  rw [bSet.subset_unfold']
  refine le_iInf fun z => ?_
  rw [← deduction,show (z ∈ᴮ namedBinarySection F.val F.property) =
    (z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection M.val M.property)
    from namedBinarySection_inter_mem E M z]
  let Θ := Γ ⊓ ((z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection M.val M.property))
  change Θ ≤ z ∈ᴮ N
  let Δ := Θ ⊓ (z ∈ᴮ N)ᶜ
  suffices hBot : Δ ≤ ⊥ by
    have hh := deduction.mp hBot
    simpa only [_root_.imp,compl_compl,sup_bot_eq] using hh
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hE : Δ ≤ z ∈ᴮ namedBinarySection E.val E.property := inf_le_left.trans (inf_le_right.trans inf_le_left)
  have hM : Δ ≤ z ∈ᴮ namedBinarySection M.val M.property := inf_le_left.trans (inf_le_right.trans inf_le_right)
  have hCar : Δ ≤ z ∈ᴮ binaryCarrier I :=
    bSet.mem_of_mem_subset (le_top.trans (namedBinarySection_subset E)) hE
  obtain ⟨f,hf,hZ⟩ := binaryName_measurable_representation z hCar
  obtain ⟨A,hA,hRep⟩ := Δ.property
  have hΔ : (ofSet A hA : B I) = Δ := Subtype.ext hRep
  have hReadMarker : Δ ≤ measurableBinaryName f hf ∈ᴮ namedBinarySection M.val M.property :=
    bSet.mem_congr hZ bSet.bv_refl hM
  rw [namedBinarySection_mem_measuredPoint,← hΔ] at hReadMarker
  have hLive : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → fairMarkedCircle (f ω) = marker := by
    exact ((ofSet_le_iff _ _).mp hReadMarker).mono (fun _ h hω => h hω)
  let g := fairMarkedCircle ∘ f
  let hg := fairMarkedCircle_measurePreserving.measurable.comp hf
  have hName : Δ ≤ namedMarkedCircleInput g hg =ᴮ markerName I :=
    bSet.bv_trans (hΔ.ge.trans (namedMarkedCircleInput_eq_of_ae_on g (fun _ => marker) hg measurable_const hA hLive))
      (le_top.trans (namedMarkedCircleInput_constTag (1 : Fin 3) (fun _ : Sample I => 0) measurable_const))
  have hBihimp := (le_inf ((le_inf (hΓ.trans (hOff.trans (iInf_le _ z))) hCar).trans bv_imp_elim)
    (inf_le_right : Δ ≤ (z ∈ᴮ N)ᶜ)).trans bv_imp_elim
  have hBack : Δ ≤ (z ∈ᴮ namedBinarySection E.val E.property) ⟹ (z ∈ᴮ markedCirclePreimage S) := by
    simpa only [himp_eq,_root_.imp,sup_comm] using (hBihimp.trans inf_le_left)
  have hPre : Δ ≤ z ∈ᴮ markedCirclePreimage S := (le_inf hBack hE).trans bv_imp_elim
  have hDecode : (measurableBinaryName f hf ∈ᴮ markedCirclePreimage S) =
      (namedMarkedCircleInput g hg ∈ᴮ S) := markedCirclePreimage_mem_reading S ⟨f,hf⟩
  have hMarker : Δ ≤ markerName I ∈ᴮ S :=
    bSet.mem_congr hName bSet.bv_refl ((bSet.mem_congr hZ bSet.bv_refl hPre).trans_eq hDecode)
  exact (le_inf hMarker (hΓ.trans hMiss)).trans inf_compl_eq_bot.le

/-- On any forcing condition excluding the marker, the actual completed
test probability is bounded by the named cut for 3/4. -/
theorem markedCircleProbability_le_three_quarters_of_no_marker {I : Type} {Γ : B I} (S p : Name I)
    (hP : Γ ≤ bSet.pair S p ∈ᴮ markedCircleCompletedProbabilityGraph I)
    (hMiss : Γ ≤ (markerName I ∈ᴮ S)ᶜ) :
    Γ ≤ p ⊆ᴮ measurableRationalCutName (fun _ : Sample I => (3/4 : ℝ)) measurable_const := by
  have hPre := hP.trans ((markedCircleCompletedProbabilityGraph_pair S p).le.trans inf_le_right)
  obtain ⟨E,N,hN,hOff,hReading⟩ := completedBinaryProbabilityGraph_represents hPre
  let F : SectionData I := ⟨E.val ∩ Prod.snd ⁻¹' markerStreams,
      E.property.inter (markerStreams_measurable.preimage measurable_snd)⟩
  have hNull : Γ ≤ randomCodedNull (namedBinarySection F.val F.property) :=
    namedSection_marker_success_null S N E hMiss hN hOff
  let f (ω : Sample I) := fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val)
  let u (ω : Sample I) := fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' F.val)
  have hf : Measurable f := (measurable_measure_prodMk_left E.property).ennreal_toReal
  have hu : Measurable u := (measurable_measure_prodMk_left F.property).ennreal_toReal
  have hZero := (namedBinarySectionProbability_zero_of_codedNull F hNull).trans
    (measurableRationalCutName_eq_le u (fun _ => 0) hu measurable_const)
  obtain ⟨A,hA,hRep⟩ := Γ.property
  have hΓ : (ofSet A hA : B I) = Γ := Subtype.ext hRep
  have hAlmost := (ofSet_le_iff _ _).mp (hΓ.le.trans hZero)
  have hBound : Γ ≤ measurableRationalCutName f hf ⊆ᴮ
      measurableRationalCutName (fun _ : Sample I => (3/4 : ℝ)) measurable_const := by
    rw [measurableRationalCutName_subset_eq,← hΓ]
    apply (ofSet_le_iff _ _).mpr
    filter_upwards [hAlmost] with ω hω hw
    have hNullF : fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val ∩ markerStreams) = 0 := by
      have h := hω hw
      change (fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val ∩ markerStreams)).toReal = 0 at h
      exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_ne_top fairBinaryRealMeasure _)
    have hAE : Prod.mk ω ⁻¹' E.val ≤ᵐ[fairBinaryRealMeasure] markerStreamsᶜ := by
      apply ae_iff.mpr
      convert hNullF using 2
      ext z
      change ¬ (z ∈ Prod.mk ω ⁻¹' E.val → z ∉ markerStreams) ↔
        z ∈ Prod.mk ω ⁻¹' E.val ∧ z ∈ markerStreams
      tauto
    have hμ := (measure_mono_ae hAE).trans_eq measure_markerStreams_compl
    change f ω ≤ (3/4 : ℝ)
    unfold f
    rw [measureReal_def]
    simpa using (ENNReal.toReal_mono (by finiteness : (3/4 : ℝ≥0∞) ≠ ∞) hμ)
  exact bSet.bv_rw'' (bSet.bv_symm hReading) hBound bSet.B_ext_subset_left

/-- In the actual per-target grid formula, a marker mistake makes the
test success probability at most three quarters of the marginal mass. -/
theorem markedCircleSectionProbability_marker_cap {I : Type} (T : Name I) (n : ℕ) (rule t s p : Name I)
    {Γ : B I}
    (hP : let d := markedCircleRiskNames T n
      Γ ≤ sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p)
    (hMiss : let d := markedCircleRiskNames T n
      Γ ≤ (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s (markerName I))ᶜ) :
    Γ ≤ p ⊆ᴮ measurableRationalCutName (fun _ : Sample I => (3/4 : ℝ)) measurable_const := by
  let d := markedCircleRiskNames T n
  let S := actualSuccessSection rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing
  apply markedCircleProbability_le_three_quarters_of_no_marker S p
  · exact hP.trans_eq (markedCircleRiskNames_sectionProbability T n rule t s p)
  · rw [actualSuccessSection_mem]
    exact hMiss.trans (compl_le_compl inf_le_right)

#print axioms markedCircleProbability_le_three_quarters_of_no_marker
#print axioms markedCircleSectionProbability_marker_cap

end A4MarkedCircle
