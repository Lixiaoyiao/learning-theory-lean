import LeanPapers.DirectSums.Risk.FixedMarginalCofullProductTranslations
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Fintype.Pi

/-! The finite mixture over all marker patterns in the actual iid law. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory Classical
open scoped ENNReal BigOperators

noncomputable section

local instance measurableSpaceFixedMarginalCofullMaskLaw : MeasurableSpace G := fixedMarginalCofullIdeal.space

/-- Fill an indexed marker pattern with ordinary inputs at its
nonmarker positions. -/
def fillIndexedMarkers {I : Type*} (m : I → Bool) (z : I → G) (i : I) : Point :=
  if m i then .inr () else .inl (z i)

theorem fillIndexedMarkers_measurable {I : Type*} (m : I → Bool) :
    Measurable (fillIndexedMarkers m) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : m i = true
  · simp [fillIndexedMarkers,hi]
  · simpa [fillIndexedMarkers,hi] using measurable_inl.comp (measurable_pi_apply i)

private def patternSide (b : Bool) : Set Point := if b then {Sum.inr ()} else Set.range Sum.inl

private theorem patternSide_measurable (b : Bool) : MeasurableSet (patternSide b) := by
  cases b
  · change MeasurableSet (Set.range (Sum.inl : G → Point))
    rw [← Set.image_univ]
    exact MeasurableSet.univ.inl_image
  · change MeasurableSet ({Sum.inr ()} : Set Point)
    simpa using (MeasurableSet.singleton ()).inr_image (α := G)

private theorem marginal_restrict_patternSide (b : Bool) :
    marginal.restrict (patternSide b) = (1/2 : ℝ≥0∞) •
      Measure.map (fun z : G => if b then (Sum.inr () : Point) else Sum.inl z)
        fixedMarginalCofullIdeal.measure := by
  cases b with
  | true =>
    change marginal.restrict ({Sum.inr ()} : Set Point) =
      (1/2 : ℝ≥0∞) • Measure.map (fun _ : G => (Sum.inr () : Point)) fixedMarginalCofullIdeal.measure
    rw [Measure.restrict_singleton,marginal_marker,Measure.map_const,measure_univ,one_smul]
  | false =>
    change marginal.restrict (Set.range (Sum.inl : G → Point)) =
      (1/2 : ℝ≥0∞) • Measure.map Sum.inl fixedMarginalCofullIdeal.measure
    ext s hs
    have he : s ∩ Set.range (Sum.inl : G → Point) = Sum.inl '' (Sum.inl ⁻¹' s) := by
      ext p
      constructor
      · rintro ⟨hp,⟨u,hu⟩⟩
        refine ⟨u,?_,hu⟩
        change Sum.inl u ∈ s
        rwa [hu]
      · rintro ⟨u,hu,rfl⟩
        exact ⟨hu,⟨u,rfl⟩⟩
    rw [Measure.restrict_apply hs,he,marginal_ordinary_image (measurable_inl hs),
      Measure.smul_apply,Measure.map_apply measurable_inl hs,smul_eq_mul]

/-- The set of samples with exactly the given marker pattern. -/
def exactMarkerPattern {I : Type*} (m : I → Bool) : Set (I → Point) :=
  univ.pi (fun i => patternSide (m i))

theorem exactMarkerPattern_measurable {I : Type*} [Countable I] (m : I → Bool) :
    MeasurableSet (exactMarkerPattern m) :=
  MeasurableSet.univ_pi (fun i => patternSide_measurable (m i))

/-- Common mass of each pattern in the iid half-marker experiment. -/
def markerPatternWeight (I : Type*) [Fintype I] : ℝ≥0∞ := (1/2)^Fintype.card I

theorem markerPatternWeight_pos (I : Type*) [Fintype I] : 0 < markerPatternWeight I :=
  pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.div_ne_zero.mpr ⟨one_ne_zero,by simp⟩))

/-- The real value of the common pattern mass. -/
theorem markerPatternWeight_toReal (I : Type*) [Fintype I] :
    (markerPatternWeight I).toReal = (1/2 : ℝ)^Fintype.card I := by
  simp [markerPatternWeight,ENNReal.toReal_pow]

/-- Conditioning on a specified marker pattern is equivalent to
inserting those markers into an independent ordinary array. -/
theorem restrict_exactMarkerPattern {I : Type*} [Fintype I] (m : I → Bool) :
    (Measure.pi (fun _ : I => marginal)).restrict (exactMarkerPattern m) =
      markerPatternWeight I •
        Measure.map (fillIndexedMarkers m) (fixedMarginalCofullIdeal.productMeasure I) := by
  unfold exactMarkerPattern
  rw [Measure.restrict_pi_pi]
  simp_rw [marginal_restrict_patternSide]
  unfold fillIndexedMarkers CofullIdeal.productMeasure
  let f (i : I) (z : G) : Point := if m i then .inr () else .inl z
  have hf (i : I) : Measurable (f i) := by
    unfold f
    split
    · exact measurable_const
    · exact measurable_inl
  letI (i : I) : IsProbabilityMeasure (Measure.map (f i) fixedMarginalCofullIdeal.measure) :=
    Measure.isProbabilityMeasure_map (hf i).aemeasurable
  letI (i : I) : IsFiniteMeasure ((1/2 : ℝ≥0∞) •
      Measure.map (f i) fixedMarginalCofullIdeal.measure) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    norm_num
  change Measure.pi (fun i => (1/2 : ℝ≥0∞) • Measure.map (f i) _) =
    markerPatternWeight I • Measure.map (fun (z : I → G) i => f i (z i)) _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  refine Measure.pi_eq (fun s _ => ?_)
  rw [Measure.smul_apply,Measure.pi_pi,smul_eq_mul]
  simp_rw [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  simp [markerPatternWeight]

private theorem exactMarkerPattern_disjoint {I : Type*} :
    Pairwise (fun m k => Disjoint (exactMarkerPattern (I := I) m) (exactMarkerPattern k)) := by
  classical
  intro m k h
  have hne : ∃ i, m i ≠ k i := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨i,hi⟩ := hne
  apply disjoint_left.mpr
  intro x hx hy
  have ha := hx i (mem_univ _)
  have hb := hy i (mem_univ _)
  cases hm : m i <;> cases hk : k i <;>
    simp [patternSide,hm,hk] at ha hb hi
  · rw [hb] at ha
    simp at ha
  · rw [ha] at hb
    simp at hb

private theorem exactMarkerPattern_cover {I : Type*} :
    (⋃ m : I → Bool, exactMarkerPattern m) = univ := by
  apply eq_univ_of_forall
  intro x
  let m (i : I) : Bool := match x i with
    | .inl _ => false
    | .inr _ => true
  refine mem_iUnion.mpr ⟨m,fun i _ => ?_⟩
  change x i ∈ patternSide (m i)
  cases hx : x i with
  | inl z => simp [m,hx,patternSide]
  | inr u => cases u; simp [m,hx,patternSide]

/-- The actual marked training law is a finite equal-weight mixture over
all marker patterns. -/
theorem marked_train_as_pattern_sum (I : Type*) [Fintype I] :
    Measure.pi (fun _ : I => marginal) =
      Measure.sum (fun m : I → Bool => markerPatternWeight I •
        Measure.map (fillIndexedMarkers m) (fixedMarginalCofullIdeal.productMeasure I)) := by
  have h := Measure.restrict_iUnion (μ := Measure.pi (fun _ : I => marginal))
    exactMarkerPattern_disjoint exactMarkerPattern_measurable
  rw [exactMarkerPattern_cover,Measure.restrict_univ] at h
  simpa only [restrict_exactMarkerPattern] using h

theorem filledPattern_ac (I : Type*) [Fintype I] (m : I → Bool) :
    Measure.map (fillIndexedMarkers m) (fixedMarginalCofullIdeal.productMeasure I) ≪
      Measure.pi (fun _ : I => marginal) := by
  intro s hs
  have he := (Measure.le_sum (fun m : I → Bool => markerPatternWeight I •
    Measure.map (fillIndexedMarkers m) (fixedMarginalCofullIdeal.productMeasure I)) m)
  rw [← marked_train_as_pattern_sum] at he
  have hzero := (Measure.absolutelyContinuous_of_le he) hs
  rw [Measure.smul_apply,smul_eq_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (markerPatternWeight_pos I).ne'

/-- The Bochner training expectation is the weighted sum of the
conditional expectations over marker patterns. -/
theorem marked_integral_pattern_sum {I : Type*} [Fintype I] {f : (I → Point) → ℝ}
    (hf : Integrable f (Measure.pi (fun _ : I => marginal))) :
    ∫ x, f x ∂Measure.pi (fun _ : I => marginal) =
      (markerPatternWeight I).toReal *
        ∑ m : I → Bool, ∫ z, f (fillIndexedMarkers m z)
          ∂fixedMarginalCofullIdeal.productMeasure I := by
  rw [marked_train_as_pattern_sum] at hf ⊢
  rw [integral_sum_measure hf,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [integral_smul_measure,smul_eq_mul,integral_map (fillIndexedMarkers_measurable m).aemeasurable]
  have he : Integrable f (Measure.pi (fun _ : I => marginal)) := by
    rw [marked_train_as_pattern_sum]
    exact hf
  exact (he.aemeasurable.mono_ac (filledPattern_ac I m)).aestronglyMeasurable


/-- Conditional comparisons on every marker pattern can be integrated
against the actual iid marked law. -/
theorem marked_integral_pattern_compare {I : Type*} [Fintype I] {f g k : (I → Point) → ℝ}
    (hf : Integrable f (Measure.pi (fun _ : I => marginal)))
    (hg : Integrable g (Measure.pi (fun _ : I => marginal)))
    (hk : Integrable k (Measure.pi (fun _ : I => marginal)))
    (h : ∀ m : I → Bool,
      (∫ z, k (fillIndexedMarkers m z) ∂fixedMarginalCofullIdeal.productMeasure I) ≤
      (∫ z, f (fillIndexedMarkers m z) ∂fixedMarginalCofullIdeal.productMeasure I) +
      (∫ z, g (fillIndexedMarkers m z) ∂fixedMarginalCofullIdeal.productMeasure I)) :
    (∫ x, k x ∂Measure.pi (fun _ : I => marginal)) ≤
      (∫ x, f x ∂Measure.pi (fun _ : I => marginal)) +
      (∫ x, g x ∂Measure.pi (fun _ : I => marginal)) := by
  rw [marked_integral_pattern_sum hf,marked_integral_pattern_sum hg,
    marked_integral_pattern_sum hk,← mul_add,← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => h m)) ENNReal.toReal_nonneg

end

end LeanPapers.DirectSums.Risk.CofullMarker
