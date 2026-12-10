import A4NamedCircleCompletionProjection

/-! The reverse completion comparison for the marked-circle test
carrier, using the actual randomized decoder rather than a presumed inverse. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4CodedNull A4CH A4Borel A4BooleanReal A4RationalCovers
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem ofSet_guarded_iff {I : Type} {A U V : Set (Sample I)}
    (hA : MeasurableSet A) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : (ofSet A hA : B I) ≤ bihimp (ofSet U hU) (ofSet V hV)) :
    ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → (ω ∈ U ↔ ω ∈ V) := by
  obtain ⟨hUV,hVU⟩ := le_bihimp_iff.mp h
  have h₁ : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A ∩ U → ω ∈ V :=
    (ofSet_le_iff (hA.inter hU) hV).mp ((ofSet_inter hA hU).le.trans hUV)
  have h₂ : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A ∩ V → ω ∈ U :=
    (ofSet_le_iff (hA.inter hV) hU).mp ((ofSet_inter hA hV).le.trans hVU)
  filter_upwards [h₁,h₂] with ω h₁ h₂ hA
  exact ⟨fun hu => h₁ ⟨hA,hu⟩,fun hv => h₂ ⟨hA,hv⟩⟩

set_option maxHeartbeats 1800000 in
private theorem oldDecoderSection_test {I : Type} (U N : Name I) (E K : SectionData I)
    (A W : Set (Sample I)) (hA : MeasurableSet A) (hW : MeasurableSet W)
    (x : Sample I → Input) (hx : Measurable x)
    (hU : (ofSet W hW : B I) = (namedCircleDatum x hx ∈ᴮ U))
    (hK : (ofSet A hA : B I) ≤
      namedRelativeInter (binaryCarrier I) (binaryCarrier I) N ⊆ᴮ namedBinarySection K.val K.property)
    (hOff : (ofSet A hA : B I) ≤ ⨅ z : Name I, (z ∈ᴮ binaryCarrier I) ⟹
      ((z ∈ᴮ N)ᶜ ⟹ bihimp (z ∈ᴮ markedCirclePreimage U) (z ∈ᴮ namedBinarySection E.val E.property)))
    (g : Sample I → Stream) (hg : Measurable g) :
    ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → fairMarkedCircle (g ω) = x ω →
      (ω,g ω) ∉ K.val → ((ω,g ω) ∈ E.val ↔ ω ∈ W) := by
  let z := measurableBinaryName g hg
  let u := namedCircleDatum x hx
  let d := fairMarkedCircle ∘ g
  let hd := fairMarkedCircle_measurePreserving.measurable.comp hg
  let u' := namedMarkedCircleInput d hd
  let C : Set (Sample I) := {ω | d ω = x ω}
  let K' := (fun ω => (ω,g ω)) ⁻¹' K.val
  let E' := (fun ω => (ω,g ω)) ⁻¹' E.val
  have hp : Measurable (fun ω => (ω,g ω)) := measurable_id.prodMk hg
  have hC : MeasurableSet C := measurableSet_eq_fun hd hx
  have hK' : MeasurableSet K' := K.property.preimage hp
  have hE' : MeasurableSet E' := E.property.preimage hp
  let A' := (A ∩ C) ∩ (K')ᶜ
  have hA' : MeasurableSet A' := (hA.inter hC).inter hK'.compl
  let D := (ofSet A' hA' : B I)
  have hD : D = ((ofSet A hA : B I) ⊓ ofSet C hC) ⊓ (ofSet K' hK')ᶜ := by
    unfold D A'
    rw [ofSet_inter (hA.inter hC) hK'.compl,ofSet_inter hA hC,ofSet_compl hK']
  have hΓ : D ≤ (ofSet A hA : B I) := hD.le.trans (inf_le_left.trans inf_le_left)
  have hSame : D ≤ u' =ᴮ u := by
    have he : (u' =ᴮ u) = ofSet C hC := namedCircleDatum_equality d x hd hx
    exact (hD.le.trans (inf_le_left.trans inf_le_right)).trans_eq he.symm
  have hAll : (⊤ : B I) ≤ z ∈ᴮ binaryCarrier I := measuredBinaryPoint_mem_carrier g hg
  have hZK : (z ∈ᴮ namedBinarySection K.val K.property) = ofSet K' hK' :=
    namedBinarySection_mem_measuredPoint K.val K.property g hg
  have hNo : D ≤ (z ∈ᴮ N)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hIn : D ⊓ (z ∈ᴮ N) ≤ z ∈ᴮ namedRelativeInter (binaryCarrier I) (binaryCarrier I) N := by
      rw [namedRelativeInter_mem]
      exact le_inf (le_top.trans hAll) (le_inf (le_top.trans hAll) inf_le_right)
    have hZ : D ⊓ (z ∈ᴮ N) ≤ ofSet K' hK' :=
      (bSet.mem_of_mem_subset (inf_le_left.trans (hΓ.trans hK)) hIn).trans_eq hZK
    exact (le_inf (inf_le_left.trans (hD.le.trans inf_le_right)) hZ).trans compl_inf_eq_bot.le
  have hSet : D ≤ bihimp (z ∈ᴮ markedCirclePreimage U) (z ∈ᴮ namedBinarySection E.val E.property) :=
    (le_inf ((le_inf (hΓ.trans (hOff.trans (iInf_le _ z))) (le_top.trans hAll)).trans bv_imp_elim) hNo).trans bv_imp_elim
  have hName : (z ∈ᴮ markedCirclePreimage U) = (u' ∈ᴮ U) := markedCirclePreimage_mem_reading U ⟨g,hg⟩
  have hRead : (z ∈ᴮ namedBinarySection E.val E.property) = ofSet E' hE' :=
    namedBinarySection_mem_measuredPoint E.val E.property g hg
  have hGet : D ≤ bihimp (ofSet E' hE') (ofSet W hW) := by
    rw [hU,← hRead]
    rw [hName] at hSet
    apply le_bihimp_iff.mpr
    obtain ⟨hp,hq⟩ := le_bihimp_iff.mp hSet
    refine ⟨bSet.mem_congr (inf_le_left.trans hSame) bSet.bv_refl hq,?_⟩
    exact (le_inf inf_le_left
      (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans hSame)) bSet.bv_refl inf_le_right)).trans hp
  exact (ofSet_guarded_iff hA' hE' hW hGet).mono fun ω h hAω hEq hKω =>
    h ⟨⟨hAω,hEq⟩,hKω⟩

set_option maxHeartbeats 1800000 in
private theorem projectedCircle_agreesOff {I : Type} (U N : Name I) (E K : SectionData I)
    (A : Set (Sample I)) (hA : MeasurableSet A)
    (hSub : (ofSet A hA : B I) ≤ U ⊆ᴮ markedCircleInputCarrier I)
    (hK : (ofSet A hA : B I) ≤
      namedRelativeInter (binaryCarrier I) (binaryCarrier I) N ⊆ᴮ namedBinarySection K.val K.property)
    (hOff : (ofSet A hA : B I) ≤ ⨅ z : Name I, (z ∈ᴮ binaryCarrier I) ⟹
      ((z ∈ᴮ N)ᶜ ⟹ bihimp (z ∈ᴮ markedCirclePreimage U) (z ∈ᴮ namedBinarySection E.val E.property))) :
    (ofSet A hA : B I) ≤ namedAgreesOff U (namedCircleSection (projectedCircleSection E))
      (namedCircleSection (projectedCircleException K)) := by
  let Γ := (ofSet A hA : B I)
  let V := namedCircleSection (projectedCircleSection E)
  let Z := namedCircleSection (projectedCircleException K)
  let U₁ := namedRelativeComplement U Z
  let V₁ := namedRelativeComplement V Z
  have trim (S : Name I) : Γ ≤ namedRelativeComplement S Z ⊆ᴮ S := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    exact inf_le_right.trans inf_le_left
  have hTrim : Γ ≤ U₁ =ᴮ V₁ := by
    apply namedCircleEvent_eq_of_readings 3 U₁ V₁ (bSet.subset_trans' (trim U) hSub)
      (bSet.subset_trans' (trim V) (le_top.trans (namedCircleSection_subset (projectedCircleSection E))))
    intro x hx
    let u := namedCircleDatum x hx
    obtain ⟨W,hW,hActual⟩ := (u ∈ᴮ U).property
    have hW' : (ofSet W hW : B I) = (u ∈ᴮ U) := Subtype.ext hActual
    have hProj := projectedCircleSection_test E K A W hA hW x hx (oldDecoderSection_test U N E K A W hA hW x hx hW' hK hOff)
    let V' := (fun ω => (ω,x ω)) ⁻¹' (projectedCircleSection E).val
    let Z' := (fun ω => (ω,x ω)) ⁻¹' (projectedCircleException K).val
    have hp : Measurable (fun ω => (ω,x ω)) := measurable_id.prodMk hx
    have hV' : MeasurableSet V' := (projectedCircleSection E).property.preimage hp
    have hZ' : MeasurableSet Z' := (projectedCircleException K).property.preimage hp
    have hV : (u ∈ᴮ V) = ofSet V' hV' := namedCircleSection_mem_reading _ x hx
    have hZ : (u ∈ᴮ Z) = ofSet Z' hZ' := namedCircleSection_mem_reading _ x hx
    change Γ ⊓ (u ∈ᴮ namedRelativeComplement U Z) = Γ ⊓ (u ∈ᴮ namedRelativeComplement V Z)
    rw [namedRelativeComplement_mem,namedRelativeComplement_mem,← hW',hV,hZ,← ofSet_compl,← ofSet_inter,← ofSet_inter]
    unfold Γ
    rw [← ofSet_inter,← ofSet_inter]
    apply le_antisymm
    · apply (ofSet_le_iff _ _).mpr
      filter_upwards [hProj] with ω h hIn
      exact ⟨hIn.1,(h hIn.1 hIn.2.2).mpr hIn.2.1,hIn.2.2⟩
    · apply (ofSet_le_iff _ _).mpr
      filter_upwards [hProj] with ω h hIn
      exact ⟨hIn.1,(h hIn.1 hIn.2.2).mp hIn.2.1,hIn.2.2⟩
  apply le_iInf
  intro z
  rw [← _root_.deduction]
  refine le_inf (_root_.deduction.mp ?_) (_root_.deduction.mp ?_)
  · have hZ' : (Γ ⊓ (z ∈ᴮ Z)ᶜ) ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U₁ := by
      rw [show (z ∈ᴮ U₁) = (z ∈ᴮ U) ⊓ (z ∈ᴮ Z)ᶜ from namedRelativeComplement_mem ..]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    exact (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (inf_le_left.trans hTrim)) hZ').trans
      ((namedRelativeComplement_mem V Z z).le.trans inf_le_left)
  · have hZ' : (Γ ⊓ (z ∈ᴮ Z)ᶜ) ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ V₁ := by
      rw [show (z ∈ᴮ V₁) = (z ∈ᴮ V) ⊓ (z ∈ᴮ Z)ᶜ from namedRelativeComplement_mem ..]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    exact (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans hTrim))) hZ').trans
      ((namedRelativeComplement_mem U Z z).le.trans inf_le_left)

set_option maxHeartbeats 1500000 in
private theorem projectedCircleException_named_zero {I : Type} (K : SectionData I)
    (A : Set (Sample I)) (hA : MeasurableSet A)
    (hK : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → fairBinaryRealMeasure (Prod.mk ω ⁻¹' K.val) = 0) :
    (ofSet A hA : B I) ≤ bSet.pair (namedCircleSection (projectedCircleException K)) (checkedCut 0)
      ∈ᴮ markedCircleBorelProbabilityGraph I := by
  let Γ := (ofSet A hA : B I)
  let F := projectedCircleException K
  let U := namedCircleSection F
  let m := fun ω : Sample I => (inputLaw dyadicWeights).real (Prod.mk ω ⁻¹' F.val)
  have hm : Measurable m := (measurable_measure_prodMk_left F.property).ennreal_toReal
  have hU : (⊤ : B I) ≤ U ∈ᴮ circleTaggedBorel I 3 := namedCircleSection_mem_borel F
  have hM : Γ ≤ bSet.pair U (measurableRationalCutName m hm) ∈ᴮ markedCircleCompletedProbabilityGraph I := by
    apply binaryPushforwardProbabilityGraph_of_native_section (markedCircleInputCarrier I) (markedCircleDecodeGraph I)
      U (inputLaw dyadicWeights) fairMarkedCircle fairMarkedCircle_measurePreserving F.val F.property
      (le_top.trans (namedCircleSection_subset F))
    intro f hf
    change Γ ⊓ (measurableBinaryName f hf ∈ᴮ markedCirclePreimage U) = _
    rw [show (measurableBinaryName f hf ∈ᴮ markedCirclePreimage U) =
      (namedMarkedCircleInput (fairMarkedCircle ∘ f) (fairMarkedCircle_measurePreserving.measurable.comp hf) ∈ᴮ U) from
      markedCirclePreimage_mem_reading U ⟨f,hf⟩]
    change Γ ⊓ (namedCircleDatum (fairMarkedCircle ∘ f)
      (fairMarkedCircle_measurePreserving.measurable.comp hf) ∈ᴮ namedCircleSection F) = _
    rw [namedCircleSection_mem_reading]
    rfl
  have hZero : Γ ≤ measurableRationalCutName m hm =ᴮ (checkedCut 0 : Name I) := by
    have hz : (⊤ : B I) ≤ measurableRationalCutName (fun _ : Sample I => (0 : ℝ)) measurable_const =ᴮ checkedCut 0 := by
      simpa only [Rat.cast_zero] using measurableRationalCut_const_rat (I := I) 0
    refine bSet.bv_trans (measuredCut_eq_of_ae_on m (fun _ => 0) hm measurable_const hA ?_) (le_top.trans hz)
    filter_upwards [hK] with ω hω hA
    exact congrArg ENNReal.toReal (projectedCircleException_zero K ω (hω hA))
  have h0 : Γ ≤ (checkedCut 0 : Name I) ∈ᴮ dedekindCutSpace I :=
    bSet.mem_congr bSet.bv_refl (bSet.bv_symm (le_top.trans (dedekindCutSpace_eq_roundedCutCarrier I)))
      (le_top.trans (checkedCut_typed 0))
  exact (le_inf (le_inf (le_top.trans hU) h0)
    (bSet.mem_congr (bSet.pair_congr bSet.bv_refl hZero) bSet.bv_refl hM)).trans_eq
      (markedCircleBorelProbabilityGraph_lookup U (checkedCut 0)).symm

set_option maxHeartbeats 2200000 in
/-- Every event in the original completed marked-circle test space
belongs to the canonical completion of its actual Borel law. -/
theorem markedCircleOriginalCompletion_subset_canonical {I : Type} {Γ : B I}
    (μ : NamedProbabilityCutReading Γ (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) :
    Γ ≤ markedCircleCompletedFamily I ⊆ᴮ namedCompletedFamily (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (namedBorelOuterNull (markedCircleInputCarrier I) (circleTaggedBorel I 3) μ.mass) := by
  apply namedEvent_subset_of_mem
  intro U
  let D := Γ ⊓ (U ∈ᴮ markedCircleCompletedFamily I)
  have hD : D ≤ Γ := inf_le_left
  have hU : D ≤ U ∈ᴮ markedCircleCompletedFamily I := inf_le_right
  have hSub : D ≤ U ⊆ᴮ markedCircleInputCarrier I := (hU.trans_eq (markedCircleCompletedFamily_mem U)).trans inf_le_left
  obtain ⟨p,_,hp⟩ := namedFunction_value_exists (le_top.trans (markedCircleCompletedProbabilityGraph_is_function I)) hU
  have hBin : D ≤ bSet.pair (markedCirclePreimage U) p ∈ᴮ completedBinaryProbabilityGraph I :=
    (hp.trans_eq (markedCircleCompletedProbabilityGraph_pair U p)).trans inf_le_right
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
  let V := namedCircleSection (projectedCircleSection E)
  let Z := namedCircleSection (projectedCircleException K)
  have hV : D ≤ V ∈ᴮ circleTaggedBorel I 3 := le_top.trans (namedCircleSection_mem_borel _)
  have hZ : D ≤ Z ∈ᴮ circleTaggedBorel I 3 := le_top.trans (namedCircleSection_mem_borel _)
  have hZg : D ≤ bSet.pair Z (checkedCut 0) ∈ᴮ markedCircleBorelProbabilityGraph I :=
    he.ge.trans (projectedCircleException_named_zero K A hA hZero)
  have hZero' : D ≤ μ.mass Z =ᴮ checkedCut 0 :=
    bSet.eq_of_is_func_of_eq (le_top.trans ((markedCircleBorelProbabilityGraph_is_function I).trans
      (inf_le_left.trans inf_le_left))) bSet.bv_refl ((le_inf hD hZ).trans (μ.lookup Z)) hZg
  have hAgree : D ≤ namedAgreesOff U V Z :=
    he.ge.trans (projectedCircle_agreesOff U N E K A hA (he.le.trans hSub) hK (he.le.trans hOff))
  exact namedCompletedBorel_enter μ hD hSub hV hZ hZero' hAgree

/-- The actual decoder's completed events and the canonical completed
test events are the same internal family. -/
theorem markedCircleCompletion_eq_canonical {I : Type} {Γ : B I}
    (μ : NamedProbabilityCutReading Γ (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) :
    Γ ≤ markedCircleCompletedFamily I =ᴮ namedCompletedFamily (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (namedBorelOuterNull (markedCircleInputCarrier I) (circleTaggedBorel I 3) μ.mass) :=
  bSet.subset_ext (markedCircleOriginalCompletion_subset_canonical μ) (markedCircleCanonicalCompletion_subset μ)

set_option maxHeartbeats 1700000 in
/-- Equality of the completed probability graphs as internal sets,
including all arbitrary named rows in either representation. -/
theorem markedCircleCompletedProbabilityGraph_eq_canonical {I : Type} {Γ : B I}
    (μ : NamedProbabilityCutReading Γ (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) :
    Γ ≤ markedCircleCompletedProbabilityGraph I =ᴮ μ.completion.graph := by
  let old := markedCircleCompletedProbabilityGraph I
  let C := μ.completion
  let S := namedCompletedFamily (markedCircleInputCarrier I) (circleTaggedBorel I 3)
    (namedBorelOuterNull (markedCircleInputCarrier I) (circleTaggedBorel I 3) μ.mass)
  let T := markedCircleCompletedFamily I
  have hCarriers : Γ ≤ T =ᴮ S := markedCircleCompletion_eq_canonical μ
  have hOld : (⊤ : B I) ≤ bSet.is_function T (dedekindCutSpace I) old :=
    markedCircleCompletedProbabilityGraph_is_function I
  have hFn : Γ ≤ bSet.is_function S (roundedCutCarrier (B I)) C.graph := C.is_probability.function
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ old)
    have hz : D ≤ z ∈ᴮ bSet.prod T (dedekindCutSpace I) :=
      bSet.mem_of_mem_subset (le_top.trans (hOld.trans inf_le_right)) inf_le_right
    obtain ⟨U,hU,p,_,he⟩ := bSet.mem_prod_iff₂.mp hz
    have hS : D ≤ U ∈ᴮ S := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hCarriers) hU
    have hActual : D ≤ bSet.pair U (C.reading.mass U) ∈ᴮ old :=
      markedCircleCanonicalCompletion_matches μ inf_le_left U hS
    have hp : D ≤ p =ᴮ C.reading.mass U :=
      bSet.eq_of_is_func_of_eq (le_top.trans (hOld.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl
        (bSet.mem_congr he bSet.bv_refl inf_le_right) hActual
    have hCanon : D ≤ bSet.pair U (C.reading.mass U) ∈ᴮ C.graph :=
      (le_inf inf_le_left hS).trans (C.reading.lookup U)
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hp))) bSet.bv_refl hCanon
  · apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ C.graph)
    have hz : D ≤ z ∈ᴮ bSet.prod S (roundedCutCarrier (B I)) :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hFn.trans inf_le_right)) inf_le_right
    obtain ⟨U,hU,p,_,he⟩ := bSet.mem_prod_iff₂.mp hz
    have hActual : D ≤ bSet.pair U (C.reading.mass U) ∈ᴮ old :=
      markedCircleCanonicalCompletion_matches μ inf_le_left U hU
    have hp : D ≤ p =ᴮ C.reading.mass U :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans (hFn.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl
        (bSet.mem_congr he bSet.bv_refl inf_le_right) ((le_inf inf_le_left hU).trans (C.reading.lookup U))
    exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans he (bSet.pair_congr bSet.bv_refl hp))) bSet.bv_refl hActual

#print axioms markedCircleOriginalCompletion_subset_canonical
#print axioms markedCircleCompletion_eq_canonical
#print axioms markedCircleCompletedProbabilityGraph_eq_canonical

end A4MarkedCircle

