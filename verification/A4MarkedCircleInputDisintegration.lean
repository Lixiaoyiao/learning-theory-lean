import A4NamedCircleLowerConditionalSource

/-! Disintegration of the full marked-circle decoder. Hidden binary
source information can be averaged on each actual input fibre. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical unitInterval

noncomputable section
namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool

def fairMarkedCircleInputKernel : Kernel Input Stream :=
  condDistrib id fairMarkedCircle fairBinaryRealMeasure

instance fairMarkedCircleInputKernel_isMarkov : IsMarkovKernel fairMarkedCircleInputKernel := by
  unfold fairMarkedCircleInputKernel
  infer_instance

theorem fairMarkedCircleInputKernel_disintegrates :
    inputLaw dyadicWeights ⊗ₘ fairMarkedCircleInputKernel =
      Measure.map (fun w => (fairMarkedCircle w,w)) fairBinaryRealMeasure := by
  rw [← fairMarkedCircle_measurePreserving.map_eq]
  exact compProd_map_condDistrib measurable_id.aemeasurable

private theorem decodeFiber_measurable :
    MeasurableSet {z : Input × Stream | fairMarkedCircle z.2 = z.1} :=
  measurableSet_eq_fun (fairMarkedCircle_measurePreserving.measurable.comp measurable_snd) measurable_fst

theorem fairMarkedCircleInputKernel_decode_ae :
    ∀ᵐ x ∂inputLaw dyadicWeights, ∀ᵐ w ∂fairMarkedCircleInputKernel x, fairMarkedCircle w = x := by
  let bad : Set (Input × Stream) := {z | fairMarkedCircle z.2 ≠ z.1}
  have hb : MeasurableSet bad := decodeFiber_measurable.compl
  have hF : Measurable (fun w => (fairMarkedCircle w,w)) :=
    fairMarkedCircle_measurePreserving.measurable.prodMk measurable_id
  have hbad : (inputLaw dyadicWeights ⊗ₘ fairMarkedCircleInputKernel) bad = 0 := by
    rw [fairMarkedCircleInputKernel_disintegrates,Measure.map_apply hF hb]
    have hEmpty : (fun w => (fairMarkedCircle w,w)) ⁻¹' bad = ∅ := by
      ext w
      simp [bad]
    rw [hEmpty,measure_empty]
  rw [Measure.compProd_apply hb,lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hb)] at hbad
  exact hbad.mono (fun x hx => ae_iff.mpr hx)

theorem fairMarkedCircleInputKernel_average (A : Set Stream) (hA : MeasurableSet A) :
    (∫⁻ x, fairMarkedCircleInputKernel x A ∂inputLaw dyadicWeights) = fairBinaryRealMeasure A := by
  have hF : Measurable (fun w => (fairMarkedCircle w,w)) :=
    fairMarkedCircle_measurePreserving.measurable.prodMk measurable_id
  have h := congrArg (fun η : Measure (Input × Stream) => η (univ ×ˢ A))
    fairMarkedCircleInputKernel_disintegrates
  dsimp only at h
  rw [Measure.compProd_apply_prod MeasurableSet.univ hA,setLIntegral_univ,
    Measure.map_apply hF (MeasurableSet.univ.prod hA)] at h
  have he : (fun w => (fairMarkedCircle w,w)) ⁻¹' (univ ×ˢ A) = A := by
    ext w
    simp
  rwa [he] at h

def fairMarkedCircleSectionMass {Ω : Type*} (E : Set (Ω × Stream)) (z : Ω × Input) : ℝ≥0∞ :=
  fairMarkedCircleInputKernel z.2 (Prod.mk z.1 ⁻¹' E)

theorem fairMarkedCircleSectionMass_measurable {Ω : Type*} [MeasurableSpace Ω]
    (E : Set (Ω × Stream)) (hE : MeasurableSet E) : Measurable (fairMarkedCircleSectionMass E) := by
  let κ : Kernel (Ω × Input) Stream := fairMarkedCircleInputKernel.comap Prod.snd measurable_snd
  let proj (z : (Ω × Input) × Stream) : Ω × Stream := (z.1.1,z.2)
  have hm : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hE.preimage hm)

theorem fairMarkedCircleSectionMass_average {Ω : Type*} [MeasurableSpace Ω] (E : Set (Ω × Stream))
    (hE : MeasurableSet E) (ω : Ω) :
    (∫⁻ x, fairMarkedCircleSectionMass E (ω,x) ∂inputLaw dyadicWeights) = fairBinaryRealMeasure (Prod.mk ω ⁻¹' E) :=
  fairMarkedCircleInputKernel_average _ (hE.preimage (measurable_const.prodMk measurable_id))

/-- A measurable uniform-seed lift of the full input decoder. No
injectivity property of the fair binary map is assumed. -/
theorem exists_fairMarkedCircleInputSampler :
    ∃ g : Input → I → Stream, Measurable (Function.uncurry g) ∧
      (∀ x, (volume : Measure I).map (g x) = fairMarkedCircleInputKernel x) :=
  fairMarkedCircleInputKernel.exists_measurable_map_eq_unitInterval

#print axioms fairMarkedCircleInputKernel_decode_ae
#print axioms fairMarkedCircleSectionMass_average
#print axioms exists_fairMarkedCircleInputSampler

end A4MarkedCircle

