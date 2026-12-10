import A4NamedCircleLowerConditionalMajorants
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The paired conditional failure majorants of the actual ambiguous
training sample cannot both be small. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk MeasureTheory Set Filter Lattice
open scoped bSet Flypitch ENNReal BigOperators Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- Average the fixed-site conditional failure majorants with uniform
weight on the ordinary position. -/
def conditionalFailureMean {Ω : Type*} (n : ℕ) (E : Set (Ω × Stream)) (p : Ω × G) : ℝ≥0∞ :=
  (∑ i : Fin (n+1), conditionalSlotFailureMajorant i E p) / ((n+1 : ℕ) : ℝ≥0∞)

theorem conditionalFailureMean_measurable {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (E : Set (Ω × Stream)) (hE : MeasurableSet E) :
    Measurable (conditionalFailureMean n E) := by
  unfold conditionalFailureMean
  simp only [div_eq_mul_inv]
  exact (Finset.measurable_sum _ (fun i _ => conditionalSlotFailureMajorant_measurable i E hE)).mul measurable_const

/-- A constant and a translation target giving the same one-circle
training transcript have paired conditional failure means summing to
at least one on the forcing condition. -/
theorem namedCircleAmbiguous_conditionalFailureMean_pair {I : Type}
    (A : Set (Sample I)) (hA : MeasurableSet A) (T rule : Name I) (n : ℕ)
    (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g) (E F : SectionData I)
    (hSub : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (hSmall : (ofSet A hA : B I) ≤ namedCircleParam f hf ∈ᴮ T)
    (hRule : (ofSet A hA : B I) ≤ bSet.is_func rule)
    (hE : ∀ R : BinaryReading I,
      (ofSet A hA : B I) ⊓ markerFailureAtTraining T (n+1) rule (tagged 0 (namedCircleParam f hf))
        (namedMarkedCircleIIDReading (n+1) R) ≤ ofSet ((fun ω => (ω,R.val ω)) ⁻¹' E.val)
          (E.property.preimage (measurable_id.prodMk R.property)))
    (hF : ∀ R : BinaryReading I,
      (ofSet A hA : B I) ⊓ markerFailureAtTraining T (n+1) rule (tagged 1 (namedCircleParam g hg))
        (namedMarkedCircleIIDReading (n+1) R) ≤ ofSet ((fun ω => (ω,R.val ω)) ⁻¹' F.val)
          (F.property.preimage (measurable_id.prodMk R.property))) :
    ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
      1 ≤ conditionalFailureMean n E.val (ω,f ω-g ω) + conditionalFailureMean n F.val (ω,f ω-g ω) := by
  let Γ : B I := ofSet A hA
  let t := tagged 0 (namedCircleParam f hf)
  let u := tagged 1 (namedCircleParam g hg)
  let x : Sample I → G := fun ω => f ω-g ω
  have hx : Measurable x := hf.sub hg
  have hi (i : Fin (n+1)) : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
      1 ≤ conditionalSlotFailureMajorant i E.val (ω,x ω) +
        conditionalSlotFailureMajorant i F.val (ω,x ω) := by
    let s := circleTupleName (n+1) (oneOrdinarySample i (namedCircleParam x hx))
    let P := markerFailureAtTraining T (n+1) rule t s
    let Q := markerFailureAtTraining T (n+1) rule u s
    have hBoth : Γ ⊓ Pᶜ ⊓ Qᶜ ≤ ⊥ := by
      simpa only [P,Q,markerFailureAtTraining,compl_compl] using
        markedCircle_ambiguousMarker_disjoint T rule i f g hf hg hSub hSmall hRule
    have hOr : Γ ≤ P ⊔ Q := by
      rw [← compl_compl P,← compl_compl Q,← compl_inf]
      exact le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr (by simpa only [inf_assoc] using hBoth))
    let D : Set (Sample I) := {ω | 1 ≤ conditionalSlotFailureMajorant i E.val (ω,x ω)}
    let C : Set (Sample I) := {ω | 1 ≤ conditionalSlotFailureMajorant i F.val (ω,x ω)}
    have hDM : MeasurableSet D := measurableSet_le measurable_const
      ((conditionalSlotFailureMajorant_measurable i E.val E.property).comp (measurable_id.prodMk hx))
    have hCM : MeasurableSet C := measurableSet_le measurable_const
      ((conditionalSlotFailureMajorant_measurable i F.val F.property).comp (measurable_id.prodMk hx))
    have hD : Γ ⊓ P ≤ ofSet D hDM :=
      namedMarkerFailure_le_conditionalSlotMajorant A hA T rule t i E hE x hx
    have hC : Γ ⊓ Q ≤ ofSet C hCM :=
      namedMarkerFailure_le_conditionalSlotMajorant A hA T rule u i F hF x hx
    have hEither : Γ ≤ ofSet (D ∪ C) (hDM.union hCM) := by
      refine (le_inf le_rfl hOr).trans ?_
      rw [inf_sup_left]
      exact sup_le (hD.trans ((ofSet_le_iff _ _).mpr (Eventually.of_forall fun _ h => Or.inl h)))
        (hC.trans ((ofSet_le_iff _ _).mpr (Eventually.of_forall fun _ h => Or.inr h)))
    filter_upwards [(ofSet_le_iff _ _).mp hEither] with ω hω ha
    rcases hω ha with he | hF
    · exact he.trans le_self_add
    · exact hF.trans le_add_self
  filter_upwards [ae_all_iff.mpr hi] with ω hω ha
  let N : ℝ≥0∞ := (n+1 : ℕ)
  have h0 : N ≠ 0 := by simp [N]
  have hfin : N ≠ ∞ := by simp [N]
  have hN : (∑ _ : Fin (n+1), (1 : ℝ≥0∞)) = N := by simp [N]
  let a (i : Fin (n+1)) := conditionalSlotFailureMajorant i E.val (ω,x ω)
  let b (i : Fin (n+1)) := conditionalSlotFailureMajorant i F.val (ω,x ω)
  change 1 ≤ (∑ i, a i) / N + (∑ i, b i) / N
  rw [← ENNReal.add_div,← Finset.sum_add_distrib,← ENNReal.div_self h0 hfin,← hN]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum (fun i _ => hω i ha)) _

/-- A native bound on measurable binary failures gives the corresponding
conditional ordinary-point mean, in either Haar-preserving observation
coordinate. The unsupported sets add no probability. -/
theorem conditionalFailureMean_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (E : Set (Ω × Stream)) (hE : MeasurableSet E) (ω : Ω)
    (shift : G → G) (hShift : MeasurePreserving shift haar haar)
    (q : ℝ≥0∞) (hCap : fairBinaryRealMeasure (Prod.mk ω ⁻¹' E) ≤ q) :
    (∫⁻ x, conditionalFailureMean n E (ω,shift x) ∂haar) ≤
      q / (((n+1 : ℕ) : ℝ≥0∞) * singleCircleWeight dyadicWeights n) := by
  have hMeas (i : Fin (n+1)) : Measurable (fun x => conditionalSlotFailureMajorant i E (ω,x)) :=
    (conditionalSlotFailureMajorant_measurable i E hE).comp (measurable_const.prodMk measurable_id)
  have hRow (i : Fin (n+1)) :
      (∫⁻ x, conditionalSlotFailureMajorant i E (ω,x) ∂haar) =
        ∫⁻ x, fairBinaryCircleSlotRowMass i (fun _ : Ω => 0) E (ω,x) ∂haar := by
    have hn : ∀ᵐ x ∂haar, x ∉ fairBinaryCircleSlotUnsupported i := by
      apply ae_iff.mpr
      simpa only [not_not] using fairBinaryCircleSlotUnsupported_null i
    calc
      _ = ∫⁻ x, fairBinaryCircleSlotSectionMass i E (ω,x) ∂haar :=
        lintegral_congr_ae (hn.mono fun _ h => if_neg h)
      _ = _ := ((Measure.measurePreserving_sub_left haar (0 : G)).lintegral_comp
        ((fairBinaryCircleSlotSectionMass_measurable i E hE).comp
          (measurable_const.prodMk measurable_id))).symm
  have hg : Measurable (fun x : G => conditionalFailureMean n E (ω,x)) :=
    (conditionalFailureMean_measurable n E hE).comp (measurable_const.prodMk measurable_id)
  rw [hShift.lintegral_comp hg]
  unfold conditionalFailureMean
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_sum _ (fun i _ => hMeas i)),
    lintegral_finset_sum _ (fun i _ => hMeas i)]
  simp only [hRow,← div_eq_mul_inv]
  exact fairBinaryCircleSlotRowMass_le n (fun _ : Ω => 0) E hE ω q hCap

theorem conditionalFailureMean_bad_mass_le {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (E : Set (Ω × Stream)) (hE : MeasurableSet E) (ω : Ω)
    (shift : G → G) (hShift : MeasurePreserving shift haar haar)
    (q : ℝ≥0∞) (hCap : fairBinaryRealMeasure (Prod.mk ω ⁻¹' E) ≤ q) :
    haar {x | (1/2 : ℝ≥0∞) ≤ conditionalFailureMean n E (ω,shift x)} ≤
      (q / (((n+1 : ℕ) : ℝ≥0∞) * singleCircleWeight dyadicWeights n)) / (1/2) := by
  have hM : Measurable (fun x => conditionalFailureMean n E (ω,shift x)) :=
    (conditionalFailureMean_measurable n E hE).comp (measurable_const.prodMk hShift.measurable)
  have h := (mul_meas_ge_le_lintegral (μ := haar) hM (1/2)).trans
    (conditionalFailureMean_lintegral_le n E hE ω shift hShift q hCap)
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
    (by simpa only [mul_comm] using h)

#print axioms namedCircleAmbiguous_conditionalFailureMean_pair
#print axioms conditionalFailureMean_bad_mass_le

end A4MarkedCircle
