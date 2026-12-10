import A4NamedDecoderProjectedAgreement
import A4NamedDecoderBorelLaw
import A4BinaryNullSectionEnvelope

/-! Identification of a completed fair-binary decoder law with the
canonical completion of its named Borel restriction. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4CH A4Borel A4BooleanReal A4CodedNull A4RationalCovers A4MarkedCircle
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

variable {I X : Type} [MeasurableSpace X] [MeasurableEq X]
variable {d : Stream → X} {ν : Measure X}

set_option maxHeartbeats 1500000 in
private theorem projectedDecoderException_named_zero
    (P : NamedNativePoints I X) (σ decoder : Name I)
    (hd : MeasurePreserving d fairBinaryRealMeasure ν)
    (hf : (⊤ : B I) ≤ bSet.is_func decoder)
    (hDec : ∀ f : MeasureReading I Stream, (⊤ : B I) ≤ bSet.pair (measurableBinaryName f.val f.property)
      (P.point ⟨d ∘ f.val,hd.measurable.comp f.property⟩) ∈ᴮ decoder)
    (hBorel : ∀ E, (⊤ : B I) ≤ P.event E ∈ᴮ σ)
    (K : SectionData I) (A : Set (Sample I)) (hA : MeasurableSet A)
    (hK : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → fairBinaryRealMeasure (Prod.mk ω ⁻¹' K.val) = 0) :
    (ofSet A hA : B I) ≤ bSet.pair (P.event (projectedDecoderException hd.measurable K)) (checkedCut 0)
      ∈ᴮ decoderBorelProbabilityGraph P.carrier σ decoder := by
  letI : SFinite ν := hd.map_eq ▸ (inferInstance : SFinite (Measure.map d fairBinaryRealMeasure))
  let Γ := (ofSet A hA : B I)
  let E := projectedDecoderException hd.measurable K
  let U := P.event E
  let m := fun ω : Sample I => ν.real (Prod.mk ω ⁻¹' E.val)
  have hm : Measurable m := (measurable_measure_prodMk_left E.property).ennreal_toReal
  have hU : (⊤ : B I) ≤ U ∈ᴮ σ := hBorel E
  have hM : Γ ≤ bSet.pair U (measurableRationalCutName m hm) ∈ᴮ
      binaryPushforwardCompletedProbabilityGraph P.carrier decoder := by
    apply binaryPushforwardProbabilityGraph_of_native_section P.carrier decoder U ν d hd E.val E.property
      (le_top.trans (P.event_subset E))
    intro f hf'
    let g : MeasureReading I Stream := ⟨f,hf'⟩
    let x : MeasureReading I X := ⟨d ∘ f,hd.measurable.comp hf'⟩
    rw [binaryDecoderPreimage_mem_of_output U (measuredBinaryPoint_mem_carrier f hf') (hDec g) hf,
      show (P.point x ∈ᴮ U) = NamedNativePoints.sectionTest E x from P.event_mem E x]
    rfl
  have hZero : Γ ≤ measurableRationalCutName m hm =ᴮ (checkedCut 0 : Name I) := by
    have hz : (⊤ : B I) ≤ measurableRationalCutName (fun _ : Sample I => (0 : ℝ)) measurable_const =ᴮ checkedCut 0 := by
      simpa only [Rat.cast_zero] using measurableRationalCut_const_rat (I := I) 0
    refine bSet.bv_trans (measuredCut_eq_of_ae_on m (fun _ => 0) hm measurable_const hA ?_) (le_top.trans hz)
    filter_upwards [hK] with ω hω hA
    exact congrArg ENNReal.toReal (projectedDecoderException_zero hd K ω (hω hA))
  exact (le_inf (le_inf (le_top.trans hU) (le_top.trans (checkedCut_typed 0)))
    (bSet.mem_congr (bSet.pair_congr bSet.bv_refl hZero) bSet.bv_refl hM)).trans_eq
      (decoderBorelProbabilityGraph_lookup P.carrier σ decoder U (checkedCut 0)).symm

set_option maxHeartbeats 2100000 in
/-- The original decoder's completed events are canonically completed
whenever the native section names lie in the named Borel family. -/
theorem decoderOriginalCompletion_subset_canonical {Γ : B I}
    (P : NamedNativePoints I X) (σ decoder : Name I)
    (hd : MeasurePreserving d fairBinaryRealMeasure ν)
    (hDecode : ∀ f : MeasureReading I Stream, (⊤ : B I) ≤ bSet.pair (measurableBinaryName f.val f.property)
      (P.point ⟨d ∘ f.val,hd.measurable.comp f.property⟩) ∈ᴮ decoder)
    (hDec : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) P.carrier decoder)
    (hBorel : ∀ E, (⊤ : B I) ≤ P.event E ∈ᴮ σ)
    (μ : NamedProbabilityCutReading Γ P.carrier σ (decoderBorelProbabilityGraph P.carrier σ decoder)
      (binaryPushforwardNullFamily P.carrier decoder)) :
    Γ ≤ binaryPushforwardCompletedFamily P.carrier decoder ⊆ᴮ
      namedCompletedFamily P.carrier σ (namedBorelOuterNull P.carrier σ μ.mass) := by
  apply namedEvent_subset_of_mem
  intro U
  let D := Γ ⊓ (U ∈ᴮ binaryPushforwardCompletedFamily P.carrier decoder)
  have hD : D ≤ Γ := inf_le_left
  have hU : D ≤ U ∈ᴮ binaryPushforwardCompletedFamily P.carrier decoder := inf_le_right
  have hSub : D ≤ U ⊆ᴮ P.carrier := (hU.trans_eq (binaryPushforwardCompletedFamily_mem P.carrier decoder U)).trans inf_le_left
  have hOld := binaryPushforwardCompletedProbabilityGraph_is_function P.carrier decoder
  obtain ⟨p,_,hp⟩ := namedFunction_value_exists (le_top.trans hOld) hU
  have hBin : D ≤ bSet.pair (binaryDecoderPreimage decoder U) p ∈ᴮ completedBinaryProbabilityGraph I :=
    (hp.trans_eq (binaryPushforwardCompletedProbabilityGraph_pair P.carrier decoder U p)).trans inf_le_right
  obtain ⟨E,N,hN,hOff,_⟩ := completedBinaryProbabilityGraph_represents hBin
  let N' := namedRelativeInter (binaryCarrier I) (binaryCarrier I) N
  have hNs : D ≤ N' ⊆ᴮ binaryCarrier I := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeInter_mem]
    exact inf_le_right.trans inf_le_left
  have hNN : D ≤ N' ⊆ᴮ N := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeInter_mem]
    exact inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hn : D ≤ N' ∈ᴮ binaryCodedNullFamily I :=
    (le_inf hNs (randomCodedNull_mono hNN hN)).trans_eq (binaryCodedNullFamily_mem N').symm
  obtain ⟨A,hA,hRep⟩ := D.property
  have he : (ofSet A hA : B I) = D := Subtype.ext hRep
  obtain ⟨K,hK,hZero⟩ := exists_codedNull_section_envelope A hA N' (he.le.trans hn)
  let V := P.event (projectedDecoderSection d E)
  let Z := P.event (projectedDecoderException hd.measurable K)
  have hV : D ≤ V ∈ᴮ σ := le_top.trans (hBorel _)
  have hZ : D ≤ Z ∈ᴮ σ := le_top.trans (hBorel _)
  have hF : (⊤ : B I) ≤ bSet.is_func decoder := hDec.trans (inf_le_left.trans inf_le_left)
  have hG (f : Sample I → Stream) (hf : Measurable f) : (⊤ : B I) ≤ bSet.pair (measurableBinaryName f hf)
      (P.point ⟨d ∘ f,hd.measurable.comp hf⟩) ∈ᴮ decoder := hDecode ⟨f,hf⟩
  have hZg : D ≤ bSet.pair Z (checkedCut 0) ∈ᴮ decoderBorelProbabilityGraph P.carrier σ decoder :=
    he.ge.trans (projectedDecoderException_named_zero P σ decoder hd hF hDecode hBorel K A hA hZero)
  have hAZ : D ≤ bSet.pair Z (μ.mass Z) ∈ᴮ binaryPushforwardCompletedProbabilityGraph P.carrier decoder :=
    (((le_inf hD hZ).trans (μ.lookup Z)).trans_eq
      (decoderBorelProbabilityGraph_lookup P.carrier σ decoder Z (μ.mass Z))).trans inf_le_right
  have h0Z : D ≤ bSet.pair Z (checkedCut 0) ∈ᴮ binaryPushforwardCompletedProbabilityGraph P.carrier decoder :=
    (hZg.trans_eq (decoderBorelProbabilityGraph_lookup P.carrier σ decoder Z (checkedCut 0))).trans inf_le_right
  have hZero' : D ≤ μ.mass Z =ᴮ checkedCut 0 :=
    bSet.eq_of_is_func_of_eq (le_top.trans (hOld.trans (inf_le_left.trans inf_le_left)))
      bSet.bv_refl hAZ h0Z
  have hAgree : D ≤ namedAgreesOff U V Z :=
    he.ge.trans (projectedDecoder_agreesOff P d hd.measurable decoder hF hG U N E K A hA
      (he.le.trans hSub) hK (he.le.trans hOff))
  exact namedCompletedBorel_enter μ hD hSub hV hZ hZero' hAgree

set_option maxHeartbeats 1750000 in
/-- The old graph gives the same mass as the canonical completion on
every event of the latter. -/
theorem decoderCanonicalCompletion_matches {Γ D : B I}
    (P : NamedNativePoints I X) (σ decoder : Name I)
    (hDec : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) P.carrier decoder)
    (hPre : ∀ {D : B I} {U : Name I}, D ≤ U ∈ᴮ σ → D ≤ binaryDecoderPreimage decoder U ∈ᴮ binaryBorel I)
    (μ : NamedProbabilityCutReading Γ P.carrier σ (decoderBorelProbabilityGraph P.carrier σ decoder)
      (binaryPushforwardNullFamily P.carrier decoder))
    (hD : D ≤ Γ) (U : Name I)
    (hU : D ≤ U ∈ᴮ namedCompletedFamily P.carrier σ (namedBorelOuterNull P.carrier σ μ.mass)) :
    D ≤ bSet.pair U (μ.completion.reading.mass U) ∈ᴮ binaryPushforwardCompletedProbabilityGraph P.carrier decoder := by
  let C := μ.completion
  let N₀ := namedBorelOuterNull P.carrier σ μ.mass
  obtain ⟨V,N,hV,hN,h₀,hEq⟩ := exists_namedCompletedBorel_rep μ hD hU
  have hSub : D ≤ U ⊆ᴮ P.carrier := bSet.bv_powerset_spec.mpr
    ((hU.trans_eq (namedCompletedFamily_mem _ _ _ U)).trans inf_le_left)
  have hN' : D ≤ N ∈ᴮ binaryPushforwardNullFamily P.carrier decoder :=
    (le_inf le_rfl h₀).trans (le_bihimp_iff.mp ((le_inf hD hN).trans (μ.null_iff N))).2
  have hVPorig : D ≤ bSet.pair V (μ.mass V) ∈ᴮ binaryPushforwardCompletedProbabilityGraph P.carrier decoder :=
    (((le_inf hD hV).trans (μ.lookup V)).trans_eq (decoderBorelProbabilityGraph_lookup P.carrier σ decoder V _)).trans inf_le_right
  have hMeas : D ≤ binaryDecoderPreimage decoder V ∈ᴮ measuredSectionFamily I :=
    bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (hPre hV)
  obtain ⟨E,hE⟩ := measuredSectionFamily_represents hMeas
  have hProbe : D ≤ bSet.pair V (namedSectionDataProbability E) ∈ᴮ
      binaryPushforwardCompletedProbabilityGraph P.carrier decoder :=
    binaryPushforwardProbabilityGraph_of_represented_section P.carrier decoder V E
      (sigmaEvent_subset (hD.trans μ.finite.sigma) hV) hE
  have hP : D ≤ μ.mass V =ᴮ namedSectionDataProbability E :=
    bSet.eq_of_is_func_of_eq (le_top.trans ((binaryPushforwardCompletedProbabilityGraph_is_function P.carrier decoder).trans
      (inf_le_left.trans inf_le_left))) bSet.bv_refl hVPorig hProbe
  have hPush : D ≤ bSet.pair U (namedSectionDataProbability E) ∈ᴮ binaryPushforwardCompletedProbabilityGraph P.carrier decoder :=
    binaryPushforwardCompletedProbabilityGraph_of_null_patch P.carrier decoder U V N E
      (le_top.trans hDec) hSub hE hN' hEq
  have enter (W : Name I) (hW : D ≤ W ∈ᴮ σ) : D ≤ W ∈ᴮ namedCompletedFamily P.carrier σ N₀ :=
    namedCompletedBorel_enter μ hD (sigmaEvent_subset (hD.trans μ.finite.sigma) hW) hW
      (hD.trans μ.finite.empty_mem) (hD.trans μ.finite.empty) (namedAgreesOff_of_eq bSet.bv_refl)
  have hZero : D ≤ C.reading.mass N =ᴮ checkedCut 0 :=
    bSet.bv_trans ((le_inf hD hN).trans (C.preserves_borel_mass N)) h₀
  have hUV : D ≤ C.reading.mass U =ᴮ C.reading.mass V :=
    (C.reading.finite.on hD).eq_of_agreesOff hU (enter V hV) (enter N hN) hZero hEq
  have hM : D ≤ C.reading.mass U =ᴮ namedSectionDataProbability E :=
    bSet.bv_trans hUV (bSet.bv_trans ((le_inf hD hV).trans (C.preserves_borel_mass V)) hP)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hM)) bSet.bv_refl hPush

set_option maxHeartbeats 1900000 in
/-- On a named native presentation, the original and canonical
completions have equal event families and equal probability graphs. -/
theorem decoderCompletedProbability_eq_canonical {Γ : B I}
    (P : NamedNativePoints I X) (σ decoder : Name I)
    (hd : MeasurePreserving d fairBinaryRealMeasure ν)
    (hDecode : ∀ f : MeasureReading I Stream, (⊤ : B I) ≤ bSet.pair (measurableBinaryName f.val f.property)
      (P.point ⟨d ∘ f.val,hd.measurable.comp f.property⟩) ∈ᴮ decoder)
    (hDec : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) P.carrier decoder)
    (hBorel : ∀ E, (⊤ : B I) ≤ P.event E ∈ᴮ σ)
    (hPre : ∀ {D : B I} {U : Name I}, D ≤ U ∈ᴮ σ → D ≤ binaryDecoderPreimage decoder U ∈ᴮ binaryBorel I)
    (μ : NamedProbabilityCutReading Γ P.carrier σ (decoderBorelProbabilityGraph P.carrier σ decoder)
      (binaryPushforwardNullFamily P.carrier decoder)) :
    (Γ ≤ binaryPushforwardCompletedFamily P.carrier decoder =ᴮ
      namedCompletedFamily P.carrier σ (namedBorelOuterNull P.carrier σ μ.mass)) ∧
    (Γ ≤ binaryPushforwardCompletedProbabilityGraph P.carrier decoder =ᴮ μ.completion.graph) := by
  let T := binaryPushforwardCompletedFamily P.carrier decoder
  let S := namedCompletedFamily P.carrier σ (namedBorelOuterNull P.carrier σ μ.mass)
  let old := binaryPushforwardCompletedProbabilityGraph P.carrier decoder
  let C := μ.completion
  have hOld : (⊤ : B I) ≤ bSet.is_function T (dedekindCutSpace I) old :=
    binaryPushforwardCompletedProbabilityGraph_is_function P.carrier decoder
  have hFn : Γ ≤ bSet.is_function S (roundedCutCarrier (B I)) C.graph := C.is_probability.function
  have lookup {D : B I} (U : Name I) (hD : D ≤ Γ) (hU : D ≤ U ∈ᴮ S) :
      D ≤ bSet.pair U (C.reading.mass U) ∈ᴮ old :=
    decoderCanonicalCompletion_matches P σ decoder hDec hPre μ hD U hU
  have hCarriers : Γ ≤ T =ᴮ S := by
    refine bSet.subset_ext (decoderOriginalCompletion_subset_canonical P σ decoder hd hDecode hDec hBorel μ) ?_
    apply namedEvent_subset_of_mem
    intro U
    have hr := lookup U inf_le_left inf_le_right
    exact bSet.mem_left_of_prod_mem ((hr.trans_eq (binaryPushforwardCompletedProbabilityGraph_pair P.carrier decoder U _)).trans inf_le_left)
  refine ⟨hCarriers,bSet.subset_ext ?_ ?_⟩
  · apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ old)
    have hz : D ≤ z ∈ᴮ bSet.prod T (dedekindCutSpace I) :=
      bSet.mem_of_mem_subset (le_top.trans (hOld.trans inf_le_right)) inf_le_right
    obtain ⟨U,hU,p,_,he⟩ := bSet.mem_prod_iff₂.mp hz
    have hS : D ≤ U ∈ᴮ S := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hCarriers) hU
    have hp : D ≤ p =ᴮ C.reading.mass U :=
      bSet.eq_of_is_func_of_eq (le_top.trans (hOld.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl
        (bSet.mem_congr he bSet.bv_refl inf_le_right) (lookup U inf_le_left hS)
    have hCanon : D ≤ bSet.pair U (C.reading.mass U) ∈ᴮ C.graph := (le_inf inf_le_left hS).trans (C.reading.lookup U)
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hp))) bSet.bv_refl hCanon
  · apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ C.graph)
    have hz : D ≤ z ∈ᴮ bSet.prod S (roundedCutCarrier (B I)) :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hFn.trans inf_le_right)) inf_le_right
    obtain ⟨U,hU,p,_,he⟩ := bSet.mem_prod_iff₂.mp hz
    have hp : D ≤ p =ᴮ C.reading.mass U :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans (hFn.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl
        (bSet.mem_congr he bSet.bv_refl inf_le_right) ((le_inf inf_le_left hU).trans (C.reading.lookup U))
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hp))) bSet.bv_refl
      (lookup U inf_le_left hU)

#print axioms decoderCompletedProbability_eq_canonical

end A4Probability

