import A4RationalNullCovers
import A4VaryingRationalNames

/-! Fresh named random reals avoid interval covers whose endpoint names are
determined by the other coordinates. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Filter
open scoped bSet Flypitch Classical

noncomputable section

/-- The Boolean membership test for a countable interval cover with named endpoints. -/
def namedRationalIntervalCoverValue {I : Type} (a b : ℕ → ℕ → RandomRationalName I)
    (C : RandomRationalName I) : RandomRealProbabilityAlgebra I :=
  ⨅ k, ⨆ n, namedRationalCutOpenIntervalValue (a k n) (b k n) C

private theorem measurable_restrict_stream {I : Type} (S : Set I) :
    Measurable (S.restrict : (I → ℕ → Bool) → S → ℕ → Bool) :=
  measurable_pi_iff.mpr fun i : S => measurable_pi_apply i.val

private def coverSectionEvent {I : Type} (S : Set I)
    (a b : (S → ℕ → Bool) → ℕ → ℕ → ℚ) : Set ((S → ℕ → Bool) × (ℕ → Bool)) :=
  {p | fairRationalPoint p.2 ∈ rationalIntervalCoveredSet (a p.1) (b p.1)}

private theorem measurableSet_coverSectionEvent {I : Type} (S : Set I)
    (a b : (S → ℕ → Bool) → ℕ → ℕ → ℚ)
    (ha : ∀ k n, Measurable fun v => (a v k n : ℝ))
    (hb : ∀ k n, Measurable fun v => (b v k n : ℝ)) :
    MeasurableSet (coverSectionEvent S a b) := by
  have hf : Measurable (fun p : (S → ℕ → Bool) × (ℕ → Bool) => fairRationalPoint p.2) :=
    fairRationalPoint_measurePreserving.measurable.comp measurable_snd
  have h (k n : ℕ) : MeasurableSet {p : (S → ℕ → Bool) × (ℕ → Bool) |
      (a p.1 k n : ℝ) < fairRationalPoint p.2 ∧ fairRationalPoint p.2 < (b p.1 k n : ℝ)} :=
    (measurableSet_lt ((ha k n).comp measurable_fst) hf).inter
      (measurableSet_lt hf ((hb k n).comp measurable_fst))
  convert MeasurableSet.iInter (fun k => MeasurableSet.iUnion (h k)) using 1
  ext p
  simp only [coverSectionEvent,rationalIntervalCoveredSet,mem_setOf_eq,mem_iInter,mem_iUnion,mem_Ioo]

set_option maxHeartbeats 600000 in
/-- A rational interval cover determined by coordinates in `S` cannot cover
the named random Lebesgue point at a fresh coordinate. Its geometric length
budget only needs to hold almost everywhere. -/
theorem randomLebesgueCut_avoids_fresh_named_rational_cover {I : Type}
    (S : Set I) (j : I) (hj : j ∉ S) (a b : (S → ℕ → Bool) → ℕ → ℕ → ℚ)
    (ha : ∀ k n, Measurable fun v => (a v k n : ℝ))
    (hb : ∀ k n, Measurable fun v => (b v k n : ℝ))
    (hBudget : ∀ᵐ v ∂randomRealProductMeasure S, rationalIntervalCoverBudget (a v) (b v)) :
    namedRationalIntervalCoverValue
      (fun k n => measurableRationalValueName (fun ω => a (S.restrict ω) k n)
        ((ha k n).comp (measurable_restrict_stream S)))
      (fun k n => measurableRationalValueName (fun ω => b (S.restrict ω) k n)
        ((hb k n).comp (measurable_restrict_stream S)))
      (randomLebesgueCutName j) = ⊥ := by
  let Z := coverSectionEvent S a b
  have hZ : MeasurableSet Z := measurableSet_coverSectionEvent S a b ha hb
  have hNull : ∀ᵐ v ∂randomRealProductMeasure S,
      fairBinaryRealMeasure (Prod.mk v ⁻¹' Z) = 0 := by
    filter_upwards [hBudget] with v hv
    change fairBinaryRealMeasure (fairRationalPoint ⁻¹' rationalIntervalCoveredSet (a v) (b v)) = 0
    exact rationalIntervalCoveredSet_fair_preimage_zero hv
  let e : (I → ℕ → Bool) → (S → ℕ → Bool) × (ℕ → Bool) := fun ω => (S.restrict ω,ω j)
  have he : Measurable e := (measurable_restrict_stream S).prodMk (measurable_pi_apply j)
  have hBot : (ofSet (e ⁻¹' Z) (hZ.preimage he) : RandomRealProbabilityAlgebra I) = ⊥ :=
    randomRealFresh_null_event_eq_bot S j hj hZ hNull
  let E (k n : ℕ) : Set (I → ℕ → Bool) :=
    {ω | (a (S.restrict ω) k n : ℝ) < coordinateRationalPoint j ω ∧
      coordinateRationalPoint j ω < (b (S.restrict ω) k n : ℝ)}
  have hf := (coordinateRationalPoint_measurePreserving j).measurable
  have hE (k n : ℕ) : MeasurableSet (E k n) :=
    (measurableSet_lt ((ha k n).comp (measurable_restrict_stream S)) hf).inter
      (measurableSet_lt hf ((hb k n).comp (measurable_restrict_stream S)))
  have hU (k : ℕ) : MeasurableSet (⋃ n, E k n) := MeasurableSet.iUnion (hE k)
  unfold namedRationalIntervalCoverValue randomLebesgueCutName
  simp_rw [namedRationalCutOpenIntervalValue_measurable]
  change (⨅ k, ⨆ n, (ofSet (E k n) (hE k n) : RandomRealProbabilityAlgebra I)) = ⊥
  have hUnion (k : ℕ) : (⨆ n, (ofSet (E k n) (hE k n) : RandomRealProbabilityAlgebra I)) =
      ofSet (⋃ n, E k n) (hU k) := (ofSet_iUnion (E k) (hE k)).symm
  simp_rw [hUnion]
  rw [← ofSet_iInter (fun k => ⋃ n, E k n) hU,← hBot]
  apply ofSet_congr _ _ _
  ext ω
  simp only [Z,e,coverSectionEvent,rationalIntervalCoveredSet,coordinateRationalPoint,E,
    mem_setOf_eq,mem_iInter,mem_iUnion,mem_Ioo,mem_preimage]

#print axioms randomLebesgueCut_avoids_fresh_named_rational_cover

end
