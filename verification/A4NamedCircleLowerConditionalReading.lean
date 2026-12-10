import A4NamedCircleLowerConditionalSource
import A4NamedCircleProbabilityIID
import A4NamedCircleAmbiguousObservation
import A4NamedCircleTupleReadings

/-! Carry a conditional binary sample of an ambiguous observation into
the actual named training tuple. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers MeasureTheory Set Filter
open scoped bSet Flypitch ENNReal unitInterval Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (J : Type) := J → Stream
private abbrev B (J : Type) := RandomRealProbabilityAlgebra J

/-- Equality of native decoded samples gives equality with the same one-circle
training tuple used in the actual marker conflict proof. -/
theorem namedMarkedCircleIIDReading_eq_oneOrdinary_on {J : Type} {n : ℕ}
    (i : Fin (n+1)) (F : BinaryReading J) (x : Sample J → G) (hx : Measurable x)
    (A : Set (Sample J)) (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂randomRealProductMeasure J, ω ∈ A →
      fairMarkedCircleIID n (F.val ω) = singleCircleInput i (x ω)) :
    (ofSet A hA : B J) ≤ namedMarkedCircleIIDReading (n+1) F =ᴮ
      circleTupleName (n+1) (oneOrdinarySample i (namedCircleParam x hx)) := by
  unfold namedMarkedCircleIIDReading
  apply circleTupleName_congr
  intro j
  have hAt : ∀ᵐ ω ∂randomRealProductMeasure J, ω ∈ A →
      fairMarkedCircleIID n (F.val ω) j = singleCircleInput i (x ω) j :=
    h.mono (fun _ hw ha => congrFun (hw ha) j)
  let r (ω : Sample J) := fairMarkedCircleIID n (F.val ω) j
  have hr : Measurable r := (measurable_pi_apply j).comp ((fairMarkedCircleIID_measurePreserving n).measurable.comp F.property)
  change (ofSet A hA : B J) ≤ namedMarkedCircleInput r hr =ᴮ oneOrdinarySample i (namedCircleParam x hx) j
  by_cases hji : j = i
  · simp only [oneOrdinarySample,if_pos hji]
    have hEq : (ofSet A hA : B J) ≤ namedMarkedCircleInput r hr =ᴮ
        namedMarkedCircleInput (fun ω => ((2 : Fin 3),x ω)) (measurable_const.prodMk hx) := by
      apply namedMarkedCircleInput_eq_of_ae_on _ _ _ _ hA
      simpa only [singleCircleInput,if_pos hji] using hAt
    exact bSet.bv_trans hEq (le_top.trans (namedMarkedCircleInput_constTag (2 : Fin 3) x hx))
  · simp only [oneOrdinarySample,if_neg hji]
    have hEq : (ofSet A hA : B J) ≤ namedMarkedCircleInput r hr =ᴮ
        namedMarkedCircleInput (fun _ : Sample J => anchor) measurable_const := by
      apply namedMarkedCircleInput_eq_of_ae_on _ _ _ _ hA
      simpa only [singleCircleInput,if_neg hji] using hAt
    exact bSet.bv_trans hEq (le_top.trans
      (namedMarkedCircleInput_constTag (0 : Fin 3) (fun _ : Sample J => (0 : G)) measurable_const))

private theorem slotDecodeSet_measurable {n : ℕ} (i : Fin (n+1)) :
    MeasurableSet {z : G × Stream | fairMarkedCircleIID n z.2 = singleCircleInput i z.1} := by
  have h (j : Fin (n+1)) : MeasurableSet {z : G × Stream |
      fairMarkedCircleIID n z.2 j = singleCircleInput i z.1 j} := measurableSet_eq_fun
    ((measurable_pi_apply j).comp ((fairMarkedCircleIID_measurePreserving n).measurable.comp measurable_snd))
    ((measurable_pi_apply j).comp ((singleCircleInput_measurable i).comp measurable_fst))
  convert MeasurableSet.iInter h using 1
  ext z
  simp only [mem_setOf_eq,mem_iInter]
  exact funext_iff

/-- Ordinary inputs where the actual conditional kernel may fail to
decode the prescribed tuple. This is an actual measurable Haar-null set. -/
def fairBinaryCircleSlotUnsupported {n : ℕ} (i : Fin (n+1)) : Set G :=
  {x | fairBinaryCircleSlotKernel i x {w | fairMarkedCircleIID n w ≠ singleCircleInput i x} ≠ 0}

theorem fairBinaryCircleSlotUnsupported_measurable {n : ℕ} (i : Fin (n+1)) :
    MeasurableSet (fairBinaryCircleSlotUnsupported i) := by
  have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := fairBinaryCircleSlotKernel i)
    (slotDecodeSet_measurable i).compl
  exact (measurableSet_eq_fun h measurable_const).compl

theorem fairBinaryCircleSlotUnsupported_null {n : ℕ} (i : Fin (n+1)) :
    haar (fairBinaryCircleSlotUnsupported i) = 0 := by
  apply ae_iff.mp
  filter_upwards [fairBinaryCircleSlotKernel_decode_ae i] with x hx
  exact ae_iff.mp hx

/-- Once the ordinary point lies outside the unsupported set, a fixed
uniform seed gives a measurable named read of the actual ambiguous tuple
for almost every seed. No assumption on the law of the point name is needed. -/
theorem fairBinaryCircleSlotSampler_reads_on {J : Type} {n : ℕ}
    (i : Fin (n+1)) (g : G → I → Stream) (hg : Measurable (Function.uncurry g))
    (hLaw : ∀ x, (volume : Measure I).map (g x) = fairBinaryCircleSlotKernel i x)
    (x : Sample J → G) (hx : Measurable x) (A : Set (Sample J)) (hA : MeasurableSet A)
    (hGood : ∀ᵐ ω ∂randomRealProductMeasure J, ω ∈ A → x ω ∉ fairBinaryCircleSlotUnsupported i) :
    ∀ᵐ u ∂(volume : Measure I),
      (ofSet A hA : B J) ≤
        namedMarkedCircleIIDReading (n+1) ⟨fun ω => g (x ω) u,hg.comp (hx.prodMk measurable_const)⟩ =ᴮ
          circleTupleName (n+1) (oneOrdinarySample i (namedCircleParam x hx)) := by
  have hSame : ∀ᵐ ω ∂randomRealProductMeasure J, ∀ᵐ u ∂(volume : Measure I),
      ω ∈ A → fairMarkedCircleIID n (g (x ω) u) = singleCircleInput i (x ω) := by
    filter_upwards [hGood] with ω hω
    by_cases hw : ω ∈ A
    · have hEq : MeasurableSet {w | fairMarkedCircleIID n w = singleCircleInput i (x ω)} :=
        (slotDecodeSet_measurable i).preimage (measurable_const.prodMk measurable_id)
      have hM : Measurable (g (x ω)) := hg.comp (measurable_const.prodMk measurable_id)
      have hAe : ∀ᵐ z ∂(volume : Measure I).map (g (x ω)),
          fairMarkedCircleIID n z = singleCircleInput i (x ω) := by
        rw [hLaw]
        exact ae_iff.mpr (not_not.mp (hω hw))
      exact ((ae_map_iff hM.aemeasurable hEq).mp hAe).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hw h).elim)
  let P : Set (Sample J × I) := {p | p.1 ∈ A →
    fairMarkedCircleIID n (g (x p.1) p.2) = singleCircleInput i (x p.1)}
  let eval (p : Sample J × I) := (x p.1,g (x p.1) p.2)
  have hv : Measurable eval :=
    (hx.comp measurable_fst).prodMk (hg.comp ((hx.comp measurable_fst).prodMk measurable_snd))
  have hP : MeasurableSet P := by
    have he : P = (Prod.fst ⁻¹' A)ᶜ ∪ eval ⁻¹' {z : G × Stream |
        fairMarkedCircleIID n z.2 = singleCircleInput i z.1} := by
      ext p
      simp [P,eval]
      tauto
    rw [he]
    exact (hA.preimage measurable_fst).compl.union ((slotDecodeSet_measurable i).preimage hv)
  filter_upwards [(Measure.ae_ae_comm hP).mp hSame] with u hu
  exact namedMarkedCircleIIDReading_eq_oneOrdinary_on i _ x hx A hA hu

#print axioms namedMarkedCircleIIDReading_eq_oneOrdinary_on
#print axioms fairBinaryCircleSlotSampler_reads_on

end A4MarkedCircle
