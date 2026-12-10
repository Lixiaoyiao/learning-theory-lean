import A4NativeRationalNullCovers
import LeanPapers.DirectSums.Risk.StandardCircleLebesgueGap
import LeanPapers.DirectSums.Risk.FixedMarginalStandardCirclePrefixProduct

/-! The paper's Haar sections, including the exceptional translated prefix,
are exactly the sections described by rational Lebesgue cover codes. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set MeasureTheory Filter
open scoped Classical

noncomputable section

/-- The unique `(0,1]` real representative of a point of the unit circle. -/
def realRepresentative : G → ℝ := Subtype.val ∘ circleLebesgueUnitEquiv

theorem realRepresentative_embedding : MeasurableEmbedding realRepresentative :=
  (MeasurableEmbedding.subtype_coe (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (0+1)))).comp
    circleLebesgueUnitEquiv.measurableEmbedding

theorem realRepresentative_preserving : MeasurePreserving realRepresentative haar
    (volume.restrict (Ioc (0 : ℝ) (0+1))) :=
  (show MeasurePreserving (Subtype.val : Ioc (0 : ℝ) (0+1) → ℝ) lebesgueUnit
    (volume.restrict (Ioc (0 : ℝ) (0+1))) from
      ⟨measurable_subtype_coe,map_comap_subtype_coe measurableSet_Ioc _⟩).comp
    circleLebesgueUnitEquiv_preserving

/-- The real representative preserves outer mass for every circle subset. -/
theorem realRepresentative_volume_image (S : Set G) :
    volume (realRepresentative '' S) = haar S := by
  have hSub : realRepresentative '' S ⊆ Ioc (0 : ℝ) (0+1) := by
    rintro _ ⟨x,_,rfl⟩
    exact (circleLebesgueUnitEquiv x).property
  calc
    _ = volume.restrict (Ioc (0 : ℝ) (0+1)) (realRepresentative '' S) := by
      rw [Measure.restrict_apply' measurableSet_Ioc,inter_eq_left.mpr hSub]
    _ = (Measure.map realRepresentative haar) (realRepresentative '' S) := by
      rw [realRepresentative_preserving.map_eq]
    _ = _ := by rw [realRepresentative_embedding.map_apply,realRepresentative_embedding.injective.preimage_image]

/-- Haar outer-null sections on the circle are precisely those contained in
geometrically budgeted rational-interval covers of their real representatives. -/
theorem haar_eq_zero_iff_rationalRepresentativeCover (S : Set G) :
    haar S = 0 ↔ ∃ a b : ℕ → ℕ → ℚ,
      rationalIntervalCoverBudget a b ∧ realRepresentative '' S ⊆ rationalIntervalCoveredSet a b := by
  rw [← realRepresentative_volume_image S]
  exact volume_eq_zero_iff_rationalIntervalCover _

/-- Completed Haar measurability means agreement with a Borel representative
outside a rational interval cover with geometrically decreasing length. -/
theorem nullMeasurableSet_iff_rationalRepresentativeCover (S : Set G) :
    NullMeasurableSet S haar ↔ ∃ B : Set G, MeasurableSet B ∧ ∃ a b : ℕ → ℕ → ℚ,
      rationalIntervalCoverBudget a b ∧ realRepresentative '' (symmDiff S B) ⊆ rationalIntervalCoveredSet a b := by
  constructor
  · intro h
    obtain ⟨B,_,hM,hAE⟩ := h.exists_measurable_superset_ae_eq
    exact ⟨B,hM,(haar_eq_zero_iff_rationalRepresentativeCover (symmDiff S B)).mp
      (measure_symmDiff_eq_zero_iff.mpr hAE.symm)⟩
  · rintro ⟨B,hM,a,b,hBudget,hSub⟩
    have hZ := (haar_eq_zero_iff_rationalRepresentativeCover (symmDiff S B)).mpr ⟨a,b,hBudget,hSub⟩
    exact ⟨B,hM,measure_symmDiff_eq_zero_iff.mp hZ⟩

/-- The false recognition event for a fixed tuple of translation targets
and a null-prefix order has an explicit type of rational null-cover witness. -/
theorem truePrefix_translation_rationalCover {T : Set G} {r : ℕ} (e : PrefixOrder T)
    (he : ∀ t : T, haar (orderedPrefix e t) = 0) (h : Fin r → Target T) (s : G) :
    ∃ a b : ℕ → ℕ → ℚ, rationalIntervalCoverBudget a b ∧
      realRepresentative '' {x : G | x+s ∈ truePrefix e h} ⊆ rationalIntervalCoveredSet a b := by
  apply (haar_eq_zero_iff_rationalRepresentativeCover _).mp
  simpa only [not_not] using ae_iff.mp (truePrefix_translation_ae_avoid e he h s)

#print axioms realRepresentative_volume_image
#print axioms nullMeasurableSet_iff_rationalRepresentativeCover
#print axioms truePrefix_translation_rationalCover

end
end LeanPapers.DirectSums.Risk.StandardCircle
