import A4RationalRandomPoint

/-! Rational interval covers of the named uniform points in the random model. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Filter
open scoped bSet Flypitch Classical ENNReal Topology

noncomputable section

/-- A real-valued uniform point decoded from one fair binary coordinate. -/
def fairRationalPoint : (ℕ → Bool) → ℝ :=
  Subtype.val ∘ Classical.choose exists_fairBinaryRealMeasure_to_unitInterval

theorem fairRationalPoint_measurePreserving : MeasurePreserving fairRationalPoint
    fairBinaryRealMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
  unitInterval.measurePreserving_coe.comp
    (Classical.choose_spec exists_fairBinaryRealMeasure_to_unitInterval)

/-- The real decoder at a coordinate of the random forcing sample. -/
def coordinateRationalPoint {I : Type} (i : I) (ω : I → ℕ → Bool) : ℝ :=
  fairRationalPoint (ω i)

theorem coordinateRationalPoint_measurePreserving {I : Type} (i : I) :
    MeasurePreserving (coordinateRationalPoint i) (randomRealProductMeasure I)
      ((volume : Measure ℝ).restrict (Icc 0 1)) :=
  fairRationalPoint_measurePreserving.comp
    (measurePreserving_eval_infinitePi (fun _ : I => fairBinaryRealMeasure) i)

/-- The random real at a coordinate as an actual rational-cut name. -/
def randomLebesgueCutName {I : Type} (i : I) : RandomRationalName I :=
  measurableRationalCutName (coordinateRationalPoint i)
    (coordinateRationalPoint_measurePreserving i).measurable

theorem randomLebesgueCutName_isDedekind {I : Type} (i : I) :
    rationalDedekindCutValue (randomLebesgueCutName i) = ⊤ :=
  measurableRationalCut_isDedekind _ _

/-- At each level a rational interval cover has the stated total length. -/
def rationalIntervalCoverBudget (a b : ℕ → ℕ → ℚ) : Prop :=
  ∀ k, (∑' n, ENNReal.ofReal ((b k n : ℝ) - (a k n : ℝ))) ≤ (1/2 : ℝ≥0∞)^k

/-- The set covered at every level of the rational interval list. -/
def rationalIntervalCoveredSet (a b : ℕ → ℕ → ℚ) : Set ℝ :=
  ⋂ k, ⋃ n, Ioo (a k n : ℝ) (b k n : ℝ)

theorem measurableSet_rationalIntervalCoveredSet (a b : ℕ → ℕ → ℚ) :
    MeasurableSet (rationalIntervalCoveredSet a b) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

/-- A geometric total-length budget implies Lebesgue outer measure zero. -/
theorem rationalIntervalCoveredSet_volume_zero {a b : ℕ → ℕ → ℚ}
    (h : rationalIntervalCoverBudget a b) : volume (rationalIntervalCoveredSet a b) = 0 := by
  have hBound (k : ℕ) : volume (rationalIntervalCoveredSet a b) ≤ (1/2 : ℝ≥0∞)^k := calc
    _ ≤ volume (⋃ n, Ioo (a k n : ℝ) (b k n : ℝ)) := measure_mono (iInter_subset _ k)
    _ ≤ ∑' n, volume (Ioo (a k n : ℝ) (b k n : ℝ)) := measure_iUnion_le _
    _ ≤ _ := by simpa only [Real.volume_Ioo] using h k
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2 : ℝ≥0∞) < 1))
      (Eventually.of_forall hBound)) (zero_le _)

theorem rationalIntervalCoveredSet_fair_preimage_zero {a b : ℕ → ℕ → ℚ}
    (h : rationalIntervalCoverBudget a b) :
    fairBinaryRealMeasure (fairRationalPoint ⁻¹' rationalIntervalCoveredSet a b) = 0 := by
  have hMP := fairRationalPoint_measurePreserving
  have hM := measurableSet_rationalIntervalCoveredSet a b
  rw [← Measure.map_apply hMP.measurable hM,hMP.map_eq,Measure.restrict_apply hM]
  exact measure_mono_null inter_subset_left (rationalIntervalCoveredSet_volume_zero h)

/-- The Boolean formula for lying in some open interval at every cover level. -/
def rationalIntervalCoveredValue {I : Type} (a b : ℕ → ℕ → ℚ)
    (C : RandomRationalName I) : RandomRealProbabilityAlgebra I :=
  ⨅ k, ⨆ n, rationalCutOpenIntervalValue (a k n) (b k n) C

theorem rationalIntervalCoveredValue_measurable {I : Type} (a b : ℕ → ℕ → ℚ)
    (f : (I → ℕ → Bool) → ℝ) (hf : Measurable f) :
    rationalIntervalCoveredValue a b (measurableRationalCutName f hf) =
      ofSet (f ⁻¹' rationalIntervalCoveredSet a b)
        ((measurableSet_rationalIntervalCoveredSet a b).preimage hf) := by
  let A (k n : ℕ) := f ⁻¹' Ioo (a k n : ℝ) (b k n : ℝ)
  have hA (k n : ℕ) : MeasurableSet (A k n) := measurableSet_Ioo.preimage hf
  have hU (k : ℕ) : MeasurableSet (⋃ n, A k n) := MeasurableSet.iUnion (hA k)
  unfold rationalIntervalCoveredValue
  simp_rw [rationalCutOpenIntervalValue_measurable]
  change (⨅ k, ⨆ n, (ofSet (A k n) (hA k n) : RandomRealProbabilityAlgebra I)) = _
  have hUnion (k : ℕ) : (⨆ n, (ofSet (A k n) (hA k n) : RandomRealProbabilityAlgebra I)) =
      ofSet (⋃ n, A k n) (hU k) := (ofSet_iUnion (A k) (hA k)).symm
  simp_rw [hUnion]
  rw [← ofSet_iInter (fun k => ⋃ n, A k n) hU]
  apply ofSet_congr _ _ _
  simp only [rationalIntervalCoveredSet,A,preimage_iInter,preimage_iUnion]

/-- The named point is forced to avoid every fixed rational interval cover
whose per-level total lengths tend geometrically to zero. -/
theorem randomLebesgueCut_avoids_checked_rational_cover {I : Type} (i : I)
    {a b : ℕ → ℕ → ℚ} (h : rationalIntervalCoverBudget a b) :
    rationalIntervalCoveredValue a b (randomLebesgueCutName i) = ⊥ := by
  have hMP := coordinateRationalPoint_measurePreserving i
  have hM := measurableSet_rationalIntervalCoveredSet a b
  rw [randomLebesgueCutName,rationalIntervalCoveredValue_measurable]
  apply (ofSet_eq_bot_iff _).mpr
  rw [← Measure.map_apply hMP.measurable hM,hMP.map_eq,Measure.restrict_apply hM]
  exact measure_mono_null inter_subset_left (rationalIntervalCoveredSet_volume_zero h)

#print axioms randomLebesgueCutName_isDedekind
#print axioms randomLebesgueCut_avoids_checked_rational_cover

end
