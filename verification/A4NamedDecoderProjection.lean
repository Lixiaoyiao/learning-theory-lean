import A4MarkedCircleInputDisintegration
import A4NamedProbabilitySections

/-! Disintegrated projection of measured sections through any
measurable fair-binary decoder with measurable target equality. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory ProbabilityTheory Filter Lattice
open scoped ENNReal Classical unitInterval

noncomputable section
namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (J : Type) := J → Stream

variable {X : Type} [MeasurableSpace X] [MeasurableEq X]
variable {μ : Measure X} {d : Stream → X}

/-- The fair source distribution conditional on the decoded point. -/
def decodedSourceKernel (d : Stream → X) : Kernel X Stream :=
  condDistrib id d fairBinaryRealMeasure

instance decodedSourceKernel_isMarkov (d : Stream → X) : IsMarkovKernel (decodedSourceKernel d) := by
  unfold decodedSourceKernel
  infer_instance

omit [MeasurableEq X] in theorem decodedSourceKernel_disintegrates (hd : MeasurePreserving d fairBinaryRealMeasure μ) :
    μ ⊗ₘ decodedSourceKernel d = Measure.map (fun w => (d w,w)) fairBinaryRealMeasure := by
  rw [← hd.map_eq]
  exact compProd_map_condDistrib measurable_id.aemeasurable

theorem decodedSourceKernel_decode_ae (hd : MeasurePreserving d fairBinaryRealMeasure μ) :
    ∀ᵐ x ∂μ, ∀ᵐ w ∂decodedSourceKernel d x, d w = x := by
  letI : SFinite μ := hd.map_eq ▸ (inferInstance : SFinite (Measure.map d fairBinaryRealMeasure))
  let bad : Set (X × Stream) := {z | d z.2 ≠ z.1}
  have hb : MeasurableSet bad := (measurableSet_eq_fun (hd.measurable.comp measurable_snd) measurable_fst).compl
  have hF : Measurable (fun w => (d w,w)) := hd.measurable.prodMk measurable_id
  have hbad : (μ ⊗ₘ decodedSourceKernel d) bad = 0 := by
    rw [decodedSourceKernel_disintegrates hd,Measure.map_apply hF hb]
    have hEmpty : (fun w => (d w,w)) ⁻¹' bad = ∅ := by
      ext w
      simp [bad]
    rw [hEmpty,measure_empty]
  rw [Measure.compProd_apply hb,lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hb)] at hbad
  exact hbad.mono (fun _ hx => ae_iff.mpr hx)

omit [MeasurableEq X] in theorem decodedSourceKernel_average (hd : MeasurePreserving d fairBinaryRealMeasure μ)
    (A : Set Stream) (hA : MeasurableSet A) :
    (∫⁻ x, decodedSourceKernel d x A ∂μ) = fairBinaryRealMeasure A := by
  letI : SFinite μ := hd.map_eq ▸ (inferInstance : SFinite (Measure.map d fairBinaryRealMeasure))
  have hF : Measurable (fun w => (d w,w)) := hd.measurable.prodMk measurable_id
  have h := congrArg (fun η : Measure (X × Stream) => η (univ ×ˢ A))
    (decodedSourceKernel_disintegrates hd)
  dsimp only at h
  rw [Measure.compProd_apply_prod MeasurableSet.univ hA,setLIntegral_univ,
    Measure.map_apply hF (MeasurableSet.univ.prod hA)] at h
  have he : (fun w => (d w,w)) ⁻¹' (univ ×ˢ A) = A := by
    ext w
    simp
  rwa [he] at h

def decodedSectionMass {Ω : Type*} (d : Stream → X) (E : Set (Ω × Stream)) (z : Ω × X) : ℝ≥0∞ :=
  decodedSourceKernel d z.2 (Prod.mk z.1 ⁻¹' E)

omit [MeasurableEq X] in theorem decodedSectionMass_measurable {Ω : Type*} [MeasurableSpace Ω] (d : Stream → X)
    (E : Set (Ω × Stream)) (hE : MeasurableSet E) : Measurable (decodedSectionMass d E) := by
  let κ : Kernel (Ω × X) Stream := (decodedSourceKernel d).comap Prod.snd measurable_snd
  let proj (z : (Ω × X) × Stream) : Ω × Stream := (z.1.1,z.2)
  have hm : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hE.preimage hm)

omit [MeasurableEq X] in theorem decodedSectionMass_average {Ω : Type*} [MeasurableSpace Ω] (hd : MeasurePreserving d fairBinaryRealMeasure μ)
    (E : Set (Ω × Stream)) (hE : MeasurableSet E) (ω : Ω) :
    (∫⁻ x, decodedSectionMass d E (ω,x) ∂μ) = fairBinaryRealMeasure (Prod.mk ω ⁻¹' E) :=
  decodedSourceKernel_average hd _ (hE.preimage (measurable_const.prodMk measurable_id))

private def badDecodedFiber (d : Stream → X) (x : X) : ℝ≥0∞ := decodedSourceKernel d x {w | d w ≠ x}

private theorem badDecodedFiber_measurable (hd : Measurable d) : Measurable (badDecodedFiber d) :=
  Kernel.measurable_kernel_prodMk_left (κ := decodedSourceKernel d)
    (measurableSet_eq_fun (hd.comp measurable_snd) measurable_fst).compl

abbrev DecoderImageSectionData (J : Type) (X : Type) [MeasurableSpace X] :=
  {E : Set (Sample J × X) // MeasurableSet E}

def projectedDecoderSection {J : Type} (d : Stream → X) (E : SectionData J) : DecoderImageSectionData J X :=
  ⟨{z | (1/2 : ℝ≥0∞) < decodedSectionMass d E.val z},
    measurableSet_lt measurable_const (decodedSectionMass_measurable d E.val E.property)⟩

def projectedDecoderException {J : Type} (hd : Measurable d) (N : SectionData J) : DecoderImageSectionData J X :=
  ⟨{z | badDecodedFiber d z.2 ≠ 0 ∨ decodedSectionMass d N.val z ≠ 0},
    (measurableSet_eq_fun ((badDecodedFiber_measurable hd).comp measurable_snd) measurable_const).compl.union
      (measurableSet_eq_fun (decodedSectionMass_measurable d N.val N.property) measurable_const).compl⟩

theorem projectedDecoderException_zero {J : Type} (hd : MeasurePreserving d fairBinaryRealMeasure μ)
    (N : SectionData J) (ω : Sample J) (hN : fairBinaryRealMeasure (Prod.mk ω ⁻¹' N.val) = 0) :
    μ (Prod.mk ω ⁻¹' (projectedDecoderException hd.measurable N).val) = 0 := by
  have h₁ : ∀ᵐ x ∂μ, badDecodedFiber d x = 0 :=
    (decodedSourceKernel_decode_ae hd).mono fun _ hx => ae_iff.mp hx
  have hMeas : Measurable (fun x => decodedSectionMass d N.val (ω,x)) :=
    (decodedSectionMass_measurable d N.val N.property).comp (measurable_const.prodMk measurable_id)
  have h₂ : ∀ᵐ x ∂μ, decodedSectionMass d N.val (ω,x) = 0 :=
    (lintegral_eq_zero_iff hMeas).mp ((decodedSectionMass_average hd N.val N.property ω).trans hN)
  have hAe : ∀ᵐ x ∂μ, x ∉ Prod.mk ω ⁻¹' (projectedDecoderException hd.measurable N).val := by
    filter_upwards [h₁,h₂] with x hx hN
    show ¬ (badDecodedFiber d x ≠ 0 ∨ decodedSectionMass d N.val (ω,x) ≠ 0)
    simp [hx,hN]
  simpa only [not_not,setOf_mem_eq] using ae_iff.mp hAe

set_option maxHeartbeats 1550000 in
/-- Projection is correct on arbitrary measurable readings of the
decoded point, without any distribution hypothesis on those readings. -/
theorem projectedDecoderSection_test {J : Type} (hd : Measurable d) (E N : SectionData J)
    (A W : Set (Sample J)) (hA : MeasurableSet A) (hW : MeasurableSet W)
    (x : Sample J → X) (hx : Measurable x)
    (h : ∀ g : Sample J → Stream, Measurable g →
      ∀ᵐ ω ∂randomRealProductMeasure J, ω ∈ A → d (g ω) = x ω →
        (ω,g ω) ∉ N.val → ((ω,g ω) ∈ E.val ↔ ω ∈ W)) :
    ∀ᵐ ω ∂randomRealProductMeasure J, ω ∈ A → (ω,x ω) ∉ (projectedDecoderException hd N).val →
      ((ω,x ω) ∈ (projectedDecoderSection d E).val ↔ ω ∈ W) := by
  obtain ⟨sample,hSample,hLaw⟩ := (decodedSourceKernel d).exists_measurable_map_eq_unitInterval
  let g (p : Sample J × I) := sample (x p.1) p.2
  have hm : Measurable g := hSample.comp ((hx.comp measurable_fst).prodMk measurable_snd)
  let good (ω : Sample J) (u : I) : Prop :=
    ω ∈ A → d (g (ω,u)) = x ω → (ω,g (ω,u)) ∉ N.val → ((ω,g (ω,u)) ∈ E.val ↔ ω ∈ W)
  have hGood : MeasurableSet {p : Sample J × I | good p.1 p.2} := by
    let H : Set (Sample J × I) := Prod.fst ⁻¹' A
    let Q : Set (Sample J × I) := {p | d (g p) = x p.1}
    let C := (fun p => (p.1,g p)) ⁻¹' N.val
    let M := (fun p => (p.1,g p)) ⁻¹' E.val
    let L : Set (Sample J × I) := Prod.fst ⁻¹' W
    have hp : Measurable (fun p : Sample J × I => (p.1,g p)) := measurable_fst.prodMk hm
    have hQ : MeasurableSet Q := measurableSet_eq_fun (hd.comp hm) (hx.comp measurable_fst)
    have hEq : {p : Sample J × I | good p.1 p.2} = Hᶜ ∪ (Qᶜ ∪ (C ∪ ((M ∩ L) ∪ (Mᶜ ∩ Lᶜ)))) := by
      ext p
      change good p.1 p.2 ↔ p ∉ H ∨ (p ∉ Q ∨ (p ∈ C ∨ ((p ∈ M ∧ p ∈ L) ∨ (p ∉ M ∧ p ∉ L))))
      unfold good H Q C M L
      simp only [mem_preimage,mem_setOf_eq,Prod.mk.eta]
      tauto
    rw [hEq]
    exact (hA.preimage measurable_fst).compl.union (hQ.compl.union
      ((N.property.preimage hp).union (((E.property.preimage hp).inter (hW.preimage measurable_fst)).union
        ((E.property.preimage hp).compl.inter (hW.preimage measurable_fst).compl))))
  have hSlice (u : I) : ∀ᵐ ω ∂randomRealProductMeasure J, good ω u :=
    h (fun ω => g (ω,u)) (hm.comp (measurable_id.prodMk measurable_const))
  have hF := (Measure.ae_ae_comm (μ := randomRealProductMeasure J) (ν := (volume : Measure I)) hGood).mpr
    (ae_of_all _ hSlice)
  filter_upwards [hF] with ω hω hAω hN
  let y := x ω
  have hy : Measurable (sample y) := hSample.comp (measurable_const.prodMk measurable_id)
  have hBp : badDecodedFiber d y = 0 ∧ decodedSectionMass d N.val (ω,y) = 0 := by
    change ¬ (badDecodedFiber d y ≠ 0 ∨ decodedSectionMass d N.val (ω,y) ≠ 0) at hN
    simpa only [not_or,not_ne_iff] using hN
  have hEq : ∀ᵐ u ∂(volume : Measure I), d (sample y u) = y := by
    rw [ae_iff]
    exact (Measure.map_apply hy (measurableSet_eq_fun hd measurable_const).compl).symm.trans
      ((congrArg (fun m : Measure Stream => m {w | d w ≠ y}) (hLaw y)).trans hBp.1)
  have hNo : ∀ᵐ u ∂(volume : Measure I), (ω,sample y u) ∉ N.val := by
    rw [ae_iff]
    simp only [not_not]
    have hNmeas : MeasurableSet (Prod.mk ω ⁻¹' N.val) :=
      N.property.preimage (measurable_const.prodMk measurable_id)
    exact (Measure.map_apply hy hNmeas).symm.trans
      ((congrArg (fun m : Measure Stream => m (Prod.mk ω ⁻¹' N.val)) (hLaw y)).trans hBp.2)
  have hMatch : ∀ᵐ u ∂(volume : Measure I), ((ω,sample y u) ∈ E.val ↔ ω ∈ W) := by
    filter_upwards [hω,hEq,hNo] with u hu he hc
    exact hu hAω he hc
  let Z := (Prod.mk ω ∘ sample y) ⁻¹' E.val
  have hMass : decodedSectionMass d E.val (ω,y) = (volume : Measure I) Z := by
    show decodedSourceKernel d y (Prod.mk ω ⁻¹' E.val) = _
    have hEmeas : MeasurableSet (Prod.mk ω ⁻¹' E.val) :=
      E.property.preimage (measurable_const.prodMk measurable_id)
    rw [← hLaw y,Measure.map_apply hy hEmeas]
    rfl
  by_cases hWin : ω ∈ W
  · have hZ : Z =ᵐ[(volume : Measure I)] (univ : Set I) := hMatch.mono fun _ h =>
      propext (iff_true_intro (h.mpr hWin))
    change (1/2 : ℝ≥0∞) < decodedSectionMass d E.val (ω,y) ↔ _
    rw [hMass,measure_congr hZ,measure_univ]
    norm_num [hWin]
  · have hZ : Z =ᵐ[(volume : Measure I)] (∅ : Set I) := hMatch.mono fun _ h =>
      propext (iff_false_intro (fun ht => hWin (h.mp ht)))
    change (1/2 : ℝ≥0∞) < decodedSectionMass d E.val (ω,y) ↔ _
    rw [hMass,measure_congr hZ,measure_empty]
    simp [hWin]

#print axioms decodedSourceKernel_disintegrates
#print axioms projectedDecoderException_zero
#print axioms projectedDecoderSection_test

end A4Probability

