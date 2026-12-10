import A4NamedDecoderImageSections
import A4NamedCircleCompletionMatching

/-! The exact map from source-section representation to a projected
named representative for a general decoder. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4MarkedCircle A4CH A4Borel Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4Probability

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
private theorem oldDecoderSection_test {I X : Type} [MeasurableSpace X] [MeasurableEq X]
    (P : NamedNativePoints I X) (f : Stream → X) (hf : Measurable f) (decoder : Name I)
    (hFun : (⊤ : B I) ≤ bSet.is_func decoder)
    (hDecode : ∀ g : Sample I → Stream, ∀ hg : Measurable g, (⊤ : B I) ≤
      bSet.pair (measurableBinaryName g hg) (P.point ⟨f ∘ g,hf.comp hg⟩) ∈ᴮ decoder)
    (U N : Name I) (E K : SectionData I)
    (A W : Set (Sample I)) (hA : MeasurableSet A) (hW : MeasurableSet W)
    (x : Sample I → X) (hx : Measurable x)
    (hU : (ofSet W hW : B I) = (P.point ⟨x,hx⟩ ∈ᴮ U))
    (hK : (ofSet A hA : B I) ≤
      namedRelativeInter (binaryCarrier I) (binaryCarrier I) N ⊆ᴮ namedBinarySection K.val K.property)
    (hOff : (ofSet A hA : B I) ≤ ⨅ z : Name I, (z ∈ᴮ binaryCarrier I) ⟹
      ((z ∈ᴮ N)ᶜ ⟹ bihimp (z ∈ᴮ binaryDecoderPreimage decoder U) (z ∈ᴮ namedBinarySection E.val E.property)))
    (g : Sample I → Stream) (hg : Measurable g) :
    ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → f (g ω) = x ω →
      (ω,g ω) ∉ K.val → ((ω,g ω) ∈ E.val ↔ ω ∈ W) := by
  let z := measurableBinaryName g hg
  let u := P.point ⟨x,hx⟩
  let d := f ∘ g
  let hd := hf.comp hg
  let u' := P.point ⟨d,hd⟩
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
    have he : (u' =ᴮ u) = ofSet C hC := P.point_eq ⟨d,hd⟩ ⟨x,hx⟩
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
  have hSet : D ≤ bihimp (z ∈ᴮ binaryDecoderPreimage decoder U) (z ∈ᴮ namedBinarySection E.val E.property) :=
    (le_inf ((le_inf (hΓ.trans (hOff.trans (iInf_le _ z))) (le_top.trans hAll)).trans bv_imp_elim) hNo).trans bv_imp_elim
  have hName : (z ∈ᴮ binaryDecoderPreimage decoder U) = (u' ∈ᴮ U) := binaryDecoderPreimage_mem_of_output U hAll (hDecode g hg) hFun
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
/-- For any decoder represented by exact measurable point names,
the native probability-based representative agrees off the projected
exception throughout the Boolean condition. -/
theorem projectedDecoder_agreesOff {I X : Type} [MeasurableSpace X] [MeasurableEq X]
    (P : NamedNativePoints I X) (f : Stream → X) (hf : Measurable f) (decoder : Name I)
    (hFun : (⊤ : B I) ≤ bSet.is_func decoder)
    (hDecode : ∀ g : Sample I → Stream, ∀ hg : Measurable g, (⊤ : B I) ≤
      bSet.pair (measurableBinaryName g hg) (P.point ⟨f ∘ g,hf.comp hg⟩) ∈ᴮ decoder)
    (U N : Name I) (E K : SectionData I)
    (A : Set (Sample I)) (hA : MeasurableSet A)
    (hSub : (ofSet A hA : B I) ≤ U ⊆ᴮ P.carrier)
    (hK : (ofSet A hA : B I) ≤
      namedRelativeInter (binaryCarrier I) (binaryCarrier I) N ⊆ᴮ namedBinarySection K.val K.property)
    (hOff : (ofSet A hA : B I) ≤ ⨅ z : Name I, (z ∈ᴮ binaryCarrier I) ⟹
      ((z ∈ᴮ N)ᶜ ⟹ bihimp (z ∈ᴮ binaryDecoderPreimage decoder U) (z ∈ᴮ namedBinarySection E.val E.property))) :
    (ofSet A hA : B I) ≤ namedAgreesOff U (P.event (projectedDecoderSection f E))
      (P.event (projectedDecoderException hf K)) := by
  let Γ := (ofSet A hA : B I)
  let V := P.event (projectedDecoderSection f E)
  let Z := P.event (projectedDecoderException hf K)
  let U₁ := namedRelativeComplement U Z
  let V₁ := namedRelativeComplement V Z
  have trim (S : Name I) : Γ ≤ namedRelativeComplement S Z ⊆ᴮ S := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    exact inf_le_right.trans inf_le_left
  have hTrim : Γ ≤ U₁ =ᴮ V₁ := by
    apply P.event_eq_of_readings (bSet.subset_trans' (trim U) hSub)
      (bSet.subset_trans' (trim V) (le_top.trans (P.event_subset (projectedDecoderSection f E))))
    intro xRead
    let x := xRead.val
    let hx := xRead.property
    let u := P.point xRead
    obtain ⟨W,hW,hActual⟩ := (u ∈ᴮ U).property
    have hW' : (ofSet W hW : B I) = (u ∈ᴮ U) := Subtype.ext hActual
    have hProj := projectedDecoderSection_test hf E K A W hA hW x hx (oldDecoderSection_test P f hf decoder hFun hDecode U N E K A W hA hW x hx hW' hK hOff)
    let V' := (fun ω => (ω,x ω)) ⁻¹' (projectedDecoderSection f E).val
    let Z' := (fun ω => (ω,x ω)) ⁻¹' (projectedDecoderException hf K).val
    have hp : Measurable (fun ω => (ω,x ω)) := measurable_id.prodMk hx
    have hV' : MeasurableSet V' := (projectedDecoderSection f E).property.preimage hp
    have hZ' : MeasurableSet Z' := (projectedDecoderException hf K).property.preimage hp
    have hV : (u ∈ᴮ V) = ofSet V' hV' := P.event_mem _ xRead
    have hZ : (u ∈ᴮ Z) = ofSet Z' hZ' := P.event_mem _ xRead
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


#print axioms projectedDecoder_agreesOff

end A4Probability

