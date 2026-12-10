import A4NamedCircleLowerConditionalSource
import A4NamedCircleLowerGridMarkov

/-! The actual named risk cap bounds the shifted conditional Haar row. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk MeasureTheory Set Filter Lattice
open scoped bSet Flypitch ENNReal

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- An actual named grid risk bound for a constant target yields a
measurable Haar row of conditional low-success masses. Its mean over
ordinary sites is at most eight times the risk threshold divided by the
full probability that exactly one ordinary observation was drawn. -/
theorem markedCircleAdmissible_namedGrid_conditional_row_mass {I : Type}
    (A : Set (Sample I)) (hA : MeasurableSet A) (T rule : Name I) (n : ℕ)
    (f : Sample I → G) (hf : Measurable f) (q : ℚ)
    (hSmall : (ofSet A hA : B I) ≤ namedCircleParam f hf ∈ᴮ T)
    (hRule : (ofSet A hA : B I) ≤ (markedCircleRiskNames T (n+1)).admissible rule)
    (hGrid : ∀ m : ℕ, 0 < m → (ofSet A hA : B I) ≤
      ((markedCircleRiskNames T (n+1)).below rule (tagged 0 (namedCircleParam f hf))
        (bSet.of_nat m) (rationalNameTag q))ᶜ) :
    let d := markedCircleRiskNames T (n+1)
    let Γ : B I := ofSet A hA
    let t := tagged 0 (namedCircleParam f hf)
    ∃ score : (Sample I × Stream) → ℝ, ∃ hs : Measurable score, ∃ c : Name I,
      (∀ z, 0 ≤ score z ∧ score z ≤ 1) ∧ (Γ ≤ randomNullCodeValid c) ∧
      (∀ (F : BinaryReading I) (p : Name I),
        let z := binaryReadingName F
        let xs := namedMarkedCircleIIDReading (n+1) F
        Γ ⊓ (randomNullCodeCovers c z)ᶜ ⊓
          sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t xs d.testing d.testMeasure p ≤
          p =ᴮ measurableRationalCutName (fun ω => score (ω,F.val ω))
            (hs.comp (measurable_id.prodMk F.property))) ∧
      (∀ i : Fin (n+1), Measurable (fairBinaryCircleSlotRowMass i f {z | score z < 7/8})) ∧
      ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
        ((∑ i : Fin (n+1), ∫⁻ s, fairBinaryCircleSlotRowMass i f {z | score z < 7/8} (ω,s) ∂haar)
          / ((n+1 : ℕ) : ℝ≥0∞)) ≤
            ENNReal.ofReal (8*(q:ℝ)) / (((n+1 : ℕ) : ℝ≥0∞) * singleCircleWeight dyadicWeights n) := by
  let t := tagged 0 (namedCircleParam f hf)
  have ht : (ofSet A hA : B I) ≤ t ∈ᴮ (markedCircleRiskNames T (n+1)).targets :=
    constantTarget_mem T _ hSmall
  obtain ⟨score,hs,c,hUnit,hCode,hMatch,hCap⟩ :=
    markedCircleAdmissible_namedGrid_lowSuccess_mass A hA T (n+1) rule t q hRule ht hGrid
  let E : Set (Sample I × Stream) := {z | score z < 7/8}
  have hE : MeasurableSet E := measurableSet_lt hs measurable_const
  refine ⟨score,hs,c,hUnit,hCode,hMatch,fun i => fairBinaryCircleSlotRowMass_measurable i f hf E hE,?_⟩
  filter_upwards [hCap] with ω hω hmem
  have hm : fairBinaryRealMeasure (Prod.mk ω ⁻¹' E) ≤ ENNReal.ofReal (8*(q:ℝ)) := by
    have h : fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E) ≤ 8*(q:ℝ) := by
      have h' := hω hmem
      change fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E) / 8 ≤ (q:ℝ) at h'
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top fairBinaryRealMeasure (Prod.mk ω ⁻¹' E))]
    exact ENNReal.ofReal_le_ofReal h
  exact fairBinaryCircleSlotRowMass_le n f E hE ω _ hm

#print axioms markedCircleAdmissible_namedGrid_conditional_row_mass

end A4MarkedCircle
