import A4NamedCircleLowerMarkerRisk
import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleIID
import LeanPapers.DirectSums.Risk.IteratedSectionFiniteSums

/-! Exact grid-to-Markov and one-circle conditional training bounds. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior
open LeanPapers.DirectSums.Risk.StandardCircle
open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace A4MarkedCircle

private theorem singleCircleInput_embedding {n : ℕ} (i : Fin (n+1)) :
    MeasurableEmbedding (singleCircleInput i) := by
  have hRange : Set.range (singleCircleInput i) = singleCircleEvent i := by
    ext xs
    change xs ∈ Set.range (singleCircleInput i) ↔
      ∀ j ∈ (univ : Set (Fin (n+1))), xs j ∈ if j = i then Set.range ordinary else {anchor}
    constructor
    · rintro ⟨x,rfl⟩ j _
      by_cases h : j = i <;> simp [singleCircleInput,h]
    · intro h
      obtain ⟨x,hx⟩ : xs i ∈ Set.range ordinary := by simpa using h i (mem_univ _)
      refine ⟨x,funext fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        simpa [singleCircleInput] using hx
      · have hAnchor : xs j = anchor := by simpa [hj] using h j (mem_univ _)
        simpa [singleCircleInput,hj] using hAnchor.symm
  refine MeasurableEmbedding.of_measurable_inverse (singleCircleInput_measurable i)
    (hRange.symm ▸ singleCircleEvent_measurable i) (g := fun xs => (xs i).2)
    (measurable_snd.comp (measurable_pi_apply i)) ?_
  intro x
  simp [singleCircleInput,ordinary]

/-- The lower grid certificate for all meshes bounds the completed mass
of the low-success band by eight times the allowed risk. -/
theorem probabilityGrid_lowSuccess_mass_le {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (success : S → ℝ)
    (hMeas : AEMeasurable success μ) (hUnit : ∀ s, 0 ≤ success s ∧ success s ≤ 1)
    (q : ℝ) (hGrid : ∀ m : ℕ, 0 < m →
      1-q ≤ probabilityGridSum μ success m + 1/(m:ℝ)) :
    μ.real {s | success s < 7/8} / 8 ≤ q := by
  let bad : Set S := {s | success s < 7/8}
  have hBad : NullMeasurableSet bad μ := hMeas.nullMeasurable measurableSet_Iio
  have hI := integrable_unit_bounded hMeas.aestronglyMeasurable hUnit
  let b : S → ℝ := bad.indicator (fun _ => 1/8)
  have hb : Integrable b μ := (integrable_const (1/8:ℝ)).integrableOn.integrable_indicator₀ hBad
  have hLe (s : S) : success s ≤ 1 - b s := by
    by_cases h : s ∈ bad
    · have hs : success s < 7/8 := h
      rw [show b s = 1/8 by exact indicator_of_mem h _]
      linarith
    · rw [show b s = 0 by exact indicator_of_notMem h _,sub_zero]
      exact (hUnit s).2
  have hInt : (∫ s, success s ∂μ) ≤ 1 - μ.real bad / 8 := by
    have h := integral_mono hI ((integrable_const (1:ℝ)).sub hb) hLe
    change (∫ s, success s ∂μ) ≤ ∫ s, 1 - b s ∂μ at h
    rw [integral_sub (integrable_const _) hb,integral_const,probReal_univ,one_smul] at h
    have hB : (∫ s, b s ∂μ) = μ.real bad / 8 := by
      rw [show b = bad.indicator (fun _ => (1/8:ℝ)) from rfl,integral_indicator₀ hBad,integral_const]
      simp [smul_eq_mul,div_eq_mul_inv]
    rwa [hB] at h
  have hM (m : ℕ) (hm : 0 < m) : μ.real bad / 8 ≤ q + 1/(m:ℝ) := by
    have hUpper := (probabilityGridSum_integral_bounds μ success hMeas hUnit hm).1
    linarith [hGrid m hm]
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  have hBound := hM (m+1) (Nat.succ_pos m)
  simp only [Nat.cast_add,Nat.cast_one] at hBound
  linarith

/-- The full probability of exactly one circle observation, including the
factor n+1, multiplies the mean conditional Haar failure probability. -/
theorem singleCircle_conditional_failure_le_grid_risk (a : Weights) {n : ℕ}
    (success : (Fin (n+1) → Input) → ℝ)
    (hMeas : AEMeasurable success (Measure.pi fun _ : Fin (n+1) => inputLaw a))
    (hUnit : ∀ xs, 0 ≤ success xs ∧ success xs ≤ 1)
    (q : ℝ) (hGrid : ∀ m : ℕ, 0 < m →
      1-q ≤ probabilityGridSum (Measure.pi fun _ : Fin (n+1) => inputLaw a) success m + 1/(m:ℝ))
    (failure : Fin (n+1) → Set G)
    (hFail : ∀ i x, x ∈ failure i → success (singleCircleInput i x) ≤ 3/4) :
    ((n+1 : ℕ) : ℝ) * (singleCircleWeight a n).toReal *
      ((∑ i, haar.real (failure i)) / ((n+1 : ℕ) : ℝ)) / 8 ≤ q := by
  let μ := Measure.pi fun _ : Fin (n+1) => inputLaw a
  let bad : Set (Fin (n+1) → Input) := {xs | success xs < 7/8}
  let α := singleCircleWeight a n
  have hMarkov : μ.real bad / 8 ≤ q := probabilityGrid_lowSuccess_mass_le μ success hMeas hUnit q hGrid
  have hSub (i : Fin (n+1)) : failure i ⊆ singleCircleInput i ⁻¹' bad :=
    fun x hx => lt_of_le_of_lt (hFail i x hx) (by norm_num)
  have hHaar : α * (∑ i, haar (failure i)) ≤ μ bad := by
    calc
      _ ≤ α * ∑ i, haar (singleCircleInput i ⁻¹' bad) :=
        mul_le_mul_right (Finset.sum_le_sum (fun i _ => measure_mono (hSub i))) _
      _ = (μ.restrict (exactlyOneCircle n)) bad := by
        rw [restrict_exactlyOneCircle,Measure.sum_apply_of_countable,tsum_fintype,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Measure.smul_apply,smul_eq_mul,(singleCircleInput_embedding i).map_apply]
      _ ≤ _ := Measure.restrict_le_self (s := exactlyOneCircle n) (μ := μ) bad
  have hReal := ENNReal.toReal_mono (measure_ne_top μ bad) hHaar
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum (fun i _ => measure_ne_top haar (failure i))] at hReal
  change α.toReal * (∑ i, haar.real (failure i)) ≤ μ.real bad at hReal
  have hNonzero : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hCancel :
      ((n+1 : ℕ) : ℝ) * α.toReal * ((∑ i, haar.real (failure i)) / ((n+1 : ℕ) : ℝ)) =
      α.toReal * (∑ i, haar.real (failure i)) := by field_simp [hNonzero]
  change ((n+1 : ℕ) : ℝ) * α.toReal * _ / 8 ≤ q
  rw [hCancel]
  linarith

/-- The actual native completed iterated risk cut supplies one rule whose
conditional marker failure probabilities obey the full one-circle bound,
uniformly over all targets. -/
theorem nativeRiskUpperCut_marker_failure_bound {I A Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ}
    (obs : ((Fin (n+1) → Input) × Input) → I → A)
    (label : ((Fin (n+1) → Input) × Input) → I → Y) (q : ℚ)
    (hCut : IteratedRiskUpperCut (Measure.pi fun _ : Fin (n+1) => inputLaw dyadicWeights)
      (inputLaw dyadicWeights) obs label q) :
    ∃ rule : ((Fin (n+1) → Input) × Input) → A → Y,
      SectionDecisionAdmissible (Measure.pi fun _ : Fin (n+1) => inputLaw dyadicWeights)
        (inputLaw dyadicWeights) obs label rule ∧
      ∀ t : I, ((n+1 : ℕ) : ℝ) * (singleCircleWeight dyadicWeights n).toReal *
        ((∑ i : Fin (n+1), haar.real {x | rule (singleCircleInput i x,marker)
          (obs (singleCircleInput i x,marker) t) ≠ label (singleCircleInput i x,marker) t}) /
            ((n+1 : ℕ) : ℝ)) / 8 < (q : ℝ) := by
  let μ := Measure.pi fun _ : Fin (n+1) => inputLaw dyadicWeights
  let D := inputLaw dyadicWeights
  obtain ⟨r,hr,rule,hAdm,hGrid⟩ := (iteratedRiskUpperCut_iff_sectionGrid μ D obs label q).mp hCut
  refine ⟨rule,hAdm,fun t => ?_⟩
  let score s := D.real (decisionSuccessSection obs label rule t s)
  let failure (i : Fin (n+1)) : Set G := {x |
    rule (singleCircleInput i x,marker) (obs (singleCircleInput i x,marker) t) ≠ label (singleCircleInput i x,marker) t}
  have hUnit (s : Fin (n+1) → Input) : 0 ≤ score s ∧ score s ≤ 1 :=
    ⟨measureReal_nonneg,measureReal_le_one⟩
  have hFail (i : Fin (n+1)) (x : G) (hx : x ∈ failure i) : score (singleCircleInput i x) ≤ 3/4 := by
    have hSub : decisionSuccessSection obs label rule t (singleCircleInput i x) ⊆ ({marker} : Set Input)ᶜ := by
      intro z hz he
      have hEq : z = marker := he
      subst z
      exact hx hz
    have hMass := (measure_mono hSub (μ := D)).trans_eq dyadicInputLaw_marker_compl
    simpa using (ENNReal.toReal_mono (by finiteness : (3/4 : ℝ≥0∞) ≠ ∞) hMass)
  exact (singleCircle_conditional_failure_le_grid_risk dyadicWeights score (hAdm t).2 hUnit (r : ℝ)
    (hGrid t) failure hFail).trans_lt (by exact_mod_cast hr)

#print axioms probabilityGrid_lowSuccess_mass_le
#print axioms singleCircle_conditional_failure_le_grid_risk
#print axioms nativeRiskUpperCut_marker_failure_bound

end A4MarkedCircle
