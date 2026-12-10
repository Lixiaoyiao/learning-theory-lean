import A4NamedCircleProbabilityTransport
import Mathlib.Logic.Denumerable

/-! One fair stream supplies a finite IID marked-circle sample, including
the fresh test draw when viewed jointly with all training positions. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open MeasureTheory

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev fairCoin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private def streamIndex (n : ℕ) : ℕ ≃ Fin (n+1) × ℕ := Classical.choice inferInstance

private def streamUncurry (n : ℕ) : Stream ≃ᵐ ((Fin (n+1) × ℕ) → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) (streamIndex n)

/-- Reindexing the bits of a single stream supplies the independent rows. -/
def fairStreamIID (n : ℕ) : Stream → Fin (n+1) → Stream :=
  MeasurableEquiv.curry (Fin (n+1)) ℕ Bool ∘ streamUncurry n

theorem fairStreamIID_measurePreserving (n : ℕ) : MeasurePreserving (fairStreamIID n)
    fairBinaryRealMeasure (Measure.pi (fun _ : Fin (n+1) => fairBinaryRealMeasure)) := by
  let P : Measure ((Fin (n+1) × ℕ) → Bool) := Measure.infinitePi (fun _ => fairCoin)
  have hU : MeasurePreserving (streamUncurry n) fairBinaryRealMeasure P :=
    ⟨(streamUncurry n).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : Fin (n+1) × ℕ => fairCoin) (streamIndex n)⟩
  have hC : MeasurePreserving (MeasurableEquiv.curry (Fin (n+1)) ℕ Bool) P
      (Measure.infinitePi (fun _ : Fin (n+1) => fairBinaryRealMeasure)) :=
    ⟨(MeasurableEquiv.curry (Fin (n+1)) ℕ Bool).measurable,
      Measure.infinitePi_map_curry (fun (_ : Fin (n+1)) (_ : ℕ) => fairCoin)⟩
  rw [← Measure.infinitePi_eq_pi]
  exact hC.comp hU

/-- Independent marked-circle draws obtained from a single fair stream. -/
def fairMarkedCircleIID (n : ℕ) (w : Stream) (i : Fin (n+1)) : Input :=
  fairMarkedCircle (fairStreamIID n w i)

theorem fairMarkedCircleIID_measurePreserving (n : ℕ) :
    MeasurePreserving (fairMarkedCircleIID n) fairBinaryRealMeasure
      (Measure.pi fun _ : Fin (n+1) => inputLaw dyadicWeights) := by
  let φ (x : Fin (n+1) → Stream) (i : Fin (n+1)) : Input := fairMarkedCircle (x i)
  have hMap : MeasurePreserving φ (Measure.pi fun _ : Fin (n+1) => fairBinaryRealMeasure)
      (Measure.pi fun _ : Fin (n+1) => inputLaw dyadicWeights) := by
    refine ⟨measurable_pi_iff.mpr (fun i => fairMarkedCircle_measurePreserving.measurable.comp (measurable_pi_apply i)),?_⟩
    have h := Measure.infinitePi_map_pi (μ := fun _ : Fin (n+1) => fairBinaryRealMeasure)
      (f := fun _ : Fin (n+1) => fairMarkedCircle) (fun _ => fairMarkedCircle_measurePreserving.measurable)
    simp only [fairMarkedCircle_measurePreserving.map_eq,Measure.infinitePi_eq_pi] at h
    exact h
  exact hMap.comp (fairStreamIID_measurePreserving n)

#print axioms fairStreamIID_measurePreserving
#print axioms fairMarkedCircleIID_measurePreserving

end A4MarkedCircle
