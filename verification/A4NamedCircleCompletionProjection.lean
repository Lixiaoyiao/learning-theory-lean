import A4MarkedCircleInputDisintegration
import A4BinaryNullSectionEnvelope
import A4NamedCircleSectionsBorel

/-! Disintegrated images of completed decoder events. A measurable
representative is selected by the mass on the decoded fibre. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4CodedNull
open Set MeasureTheory ProbabilityTheory Filter Lattice
open scoped bSet Flypitch Classical ENNReal unitInterval

noncomputable section
namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (J : Type) := J → Stream
private abbrev B (J : Type) := RandomRealProbabilityAlgebra J
private abbrev Name (J : Type) := RandomRationalName J

private def badDecoderFiber (x : Input) : ℝ≥0∞ := fairMarkedCircleInputKernel x {w | fairMarkedCircle w ≠ x}

private theorem badDecoderFiber_measurable : Measurable badDecoderFiber :=
  Kernel.measurable_kernel_prodMk_left (κ := fairMarkedCircleInputKernel)
    (measurableSet_eq_fun (fairMarkedCircle_measurePreserving.measurable.comp measurable_snd) measurable_fst).compl

def projectedCircleSection {J : Type} (E : SectionData J) : CircleSectionData J 3 :=
  ⟨{z | (1/2 : ℝ≥0∞) < fairMarkedCircleSectionMass E.val z},
    measurableSet_lt measurable_const (fairMarkedCircleSectionMass_measurable E.val E.property)⟩

def projectedCircleException {J : Type} (N : SectionData J) : CircleSectionData J 3 :=
  ⟨{z | badDecoderFiber z.2 ≠ 0 ∨ fairMarkedCircleSectionMass N.val z ≠ 0},
    (measurableSet_eq_fun (badDecoderFiber_measurable.comp measurable_snd) measurable_const).compl.union
      (measurableSet_eq_fun (fairMarkedCircleSectionMass_measurable N.val N.property) measurable_const).compl⟩

theorem projectedCircleException_zero {J : Type} (N : SectionData J) (ω : Sample J)
    (hN : fairBinaryRealMeasure (Prod.mk ω ⁻¹' N.val) = 0) :
    inputLaw dyadicWeights (Prod.mk ω ⁻¹' (projectedCircleException N).val) = 0 := by
  have h₁ : ∀ᵐ x ∂inputLaw dyadicWeights, badDecoderFiber x = 0 :=
    fairMarkedCircleInputKernel_decode_ae.mono fun _ hx => ae_iff.mp hx
  have hMeas : Measurable (fun x => fairMarkedCircleSectionMass N.val (ω,x)) :=
    (fairMarkedCircleSectionMass_measurable N.val N.property).comp (measurable_const.prodMk measurable_id)
  have h₂ : ∀ᵐ x ∂inputLaw dyadicWeights, fairMarkedCircleSectionMass N.val (ω,x) = 0 :=
    (lintegral_eq_zero_iff hMeas).mp ((fairMarkedCircleSectionMass_average N.val N.property ω).trans hN)
  have hAe : ∀ᵐ x ∂inputLaw dyadicWeights, x ∉ Prod.mk ω ⁻¹' (projectedCircleException N).val := by
    filter_upwards [h₁,h₂] with x hx hN
    show ¬ (badDecoderFiber x ≠ 0 ∨ fairMarkedCircleSectionMass N.val (ω,x) ≠ 0)
    simp [hx,hN]
  simpa only [not_not,setOf_mem_eq] using ae_iff.mp hAe

set_option maxHeartbeats 1550000 in
/-- A recipient's measurable input reading need not have the native
marked marginal. Fibre averaging still respects its membership test
outside the named exceptional section. -/
theorem projectedCircleSection_test {J : Type} (E N : SectionData J)
    (A W : Set (Sample J)) (hA : MeasurableSet A) (hW : MeasurableSet W)
    (x : Sample J → Input) (hx : Measurable x)
    (h : ∀ g : Sample J → Stream, Measurable g →
      ∀ᵐ ω ∂randomRealProductMeasure J, ω ∈ A → fairMarkedCircle (g ω) = x ω →
        (ω,g ω) ∉ N.val → ((ω,g ω) ∈ E.val ↔ ω ∈ W)) :
    ∀ᵐ ω ∂randomRealProductMeasure J, ω ∈ A → (ω,x ω) ∉ (projectedCircleException N).val →
      ((ω,x ω) ∈ (projectedCircleSection E).val ↔ ω ∈ W) := by
  obtain ⟨sample,hSample,hLaw⟩ := exists_fairMarkedCircleInputSampler
  let g (p : Sample J × I) := sample (x p.1) p.2
  have hm : Measurable g := hSample.comp ((hx.comp measurable_fst).prodMk measurable_snd)
  let good (ω : Sample J) (u : I) : Prop :=
    ω ∈ A → fairMarkedCircle (g (ω,u)) = x ω → (ω,g (ω,u)) ∉ N.val → ((ω,g (ω,u)) ∈ E.val ↔ ω ∈ W)
  have hGood : MeasurableSet {p : Sample J × I | good p.1 p.2} := by
    let H : Set (Sample J × I) := Prod.fst ⁻¹' A
    let Q : Set (Sample J × I) := {p | fairMarkedCircle (g p) = x p.1}
    let C := (fun p => (p.1,g p)) ⁻¹' N.val
    let M := (fun p => (p.1,g p)) ⁻¹' E.val
    let L : Set (Sample J × I) := Prod.fst ⁻¹' W
    have hp : Measurable (fun p : Sample J × I => (p.1,g p)) := measurable_fst.prodMk hm
    have hQ : MeasurableSet Q :=
      measurableSet_eq_fun (fairMarkedCircle_measurePreserving.measurable.comp hm) (hx.comp measurable_fst)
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
  have hBp : badDecoderFiber y = 0 ∧ fairMarkedCircleSectionMass N.val (ω,y) = 0 := by
    change ¬ (badDecoderFiber y ≠ 0 ∨ fairMarkedCircleSectionMass N.val (ω,y) ≠ 0) at hN
    simpa only [not_or,not_ne_iff] using hN
  have hEq : ∀ᵐ u ∂(volume : Measure I), fairMarkedCircle (sample y u) = y := by
    rw [ae_iff]
    exact (Measure.map_apply hy (measurableSet_eq_fun
      fairMarkedCircle_measurePreserving.measurable measurable_const).compl).symm.trans
        ((congrArg (fun m : Measure Stream => m {w | fairMarkedCircle w ≠ y}) (hLaw y)).trans hBp.1)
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
  have hMass : fairMarkedCircleSectionMass E.val (ω,y) = (volume : Measure I) Z := by
    show fairMarkedCircleInputKernel y (Prod.mk ω ⁻¹' E.val) = _
    have hEmeas : MeasurableSet (Prod.mk ω ⁻¹' E.val) :=
      E.property.preimage (measurable_const.prodMk measurable_id)
    rw [← hLaw y,Measure.map_apply hy hEmeas]
    rfl
  by_cases hWin : ω ∈ W
  · have hZ : Z =ᵐ[(volume : Measure I)] (univ : Set I) := hMatch.mono fun _ h =>
      propext (iff_true_intro (h.mpr hWin))
    change (1/2 : ℝ≥0∞) < fairMarkedCircleSectionMass E.val (ω,y) ↔ _
    rw [hMass,measure_congr hZ,measure_univ]
    norm_num [hWin]
  · have hZ : Z =ᵐ[(volume : Measure I)] (∅ : Set I) := hMatch.mono fun _ h =>
      propext (iff_false_intro (fun ht => hWin (h.mp ht)))
    change (1/2 : ℝ≥0∞) < fairMarkedCircleSectionMass E.val (ω,y) ↔ _
    rw [hMass,measure_congr hZ,measure_empty]
    simp [hWin]

#print axioms projectedCircleException_zero
#print axioms projectedCircleSection_test

end A4MarkedCircle

