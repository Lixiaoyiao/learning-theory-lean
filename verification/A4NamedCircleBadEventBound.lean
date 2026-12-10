import A4NamedCircleProductUpperMass
import A4NamedCircleAsymptotic
import A4CutComparison

/-! The actual bad-event probability fits the rational threshold used by
the product risk comparison. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Lattice
open scoped ENNReal bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Sample (I : Type) := I → ℕ → Bool

theorem markedCircleBadTrainingSet_real_mass_le (n : ℕ) (largest : Fin (n+1)) :
    (productTrainLaw dyadicWeights (n+1) n).real (markedCircleBadTrainingSet n largest) ≤
      (prefixProductMassBound n : ℝ) := by
  have hv : dyadicWeights.v.toReal = (1/4 : ℝ) := by norm_num [dyadicWeights]
  have hw : dyadicWeights.w.toReal = (1/2 : ℝ) := by norm_num [dyadicWeights]
  have hvfin : dyadicWeights.v ≠ ⊤ := by simp [dyadicWeights]
  have hwfin : dyadicWeights.w ≠ ⊤ := by simp [dyadicWeights]
  have hFirst : ((n+1 : ℕ) : ℝ≥0∞) * (dyadicWeights.v * dyadicWeights.w ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n+1)) (ENNReal.mul_ne_top hvfin (ENNReal.pow_ne_top hwfin))
  have hSecond : ((n+1 : ℕ) : ℝ≥0∞) * dyadicWeights.w ^ (n+1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n+1)) (ENNReal.pow_ne_top hwfin)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFirst,hSecond⟩)
    (markedCircleBadTrainingSet_mass_le n largest)
  simp only [ENNReal.toReal_add hFirst hSecond,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,hv,hw] at h
  unfold prefixProductMassBound isolatedCircleMass
  push_cast
  rw [mul_assoc]
  simpa only [Nat.cast_add,Nat.cast_one] using h

theorem markedCircleBadTrainingEvent_cut_le {I : Type} (n : ℕ) (largest : Fin (n+1)) :
    (⊤ : B I) ≤ (measurableRationalCutName (fun _ : Sample I =>
      (productTrainLaw dyadicWeights (n+1) n).real (markedCircleBadTrainingSet n largest)) measurable_const)
        ⊆ᴮ measurableRationalCutName (fun _ : Sample I => (prefixProductMassBound n : ℝ)) measurable_const := by
  rw [measurableRationalCutName_subset_eq]
  have hSet : {ω : Sample I | (productTrainLaw dyadicWeights (n+1) n).real
      (markedCircleBadTrainingSet n largest) ≤ (prefixProductMassBound n : ℝ)} = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]
    exact markedCircleBadTrainingSet_real_mass_le n largest
  exact (ofSet_congr (μ := randomRealProductMeasure I) hSet _ MeasurableSet.univ).ge

#print axioms markedCircleBadTrainingSet_real_mass_le
#print axioms markedCircleBadTrainingEvent_cut_le

end A4MarkedCircle
