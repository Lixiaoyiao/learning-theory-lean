import LeanPapers.DirectSums.Risk.StandardCircleIteratedSetTheory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Identification of the Haar null ideal characteristics in A.4 with
those on a unit interval carrying Lebesgue measure. -/

open Set MeasureTheory
open scoped Cardinal
noncomputable section

namespace LeanPapers.DirectSums.Risk

universe u

variable {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]

private theorem nullGap_measure_image (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) (s : Set X) : ν (e '' s) = μ s := by
  rw [← he.map_eq, e.measurableEmbedding.map_apply, e.injective.preimage_image]

private theorem positiveWitnesses_transport (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) {c : Cardinal.{u}}
    (h : ∃ s : Set X, Cardinal.mk s = c ∧ μ s ≠ 0) :
    ∃ s : Set Y, Cardinal.mk s = c ∧ ν s ≠ 0 := by
  obtain ⟨s,hc,hs⟩ := h
  exact ⟨e '' s,(Cardinal.mk_image_eq e.injective).trans hc,(nullGap_measure_image e he s).symm ▸ hs⟩

theorem nullIdealUniformity_congr (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) : nullIdealUniformity μ = nullIdealUniformity ν := by
  unfold nullIdealUniformity
  congr 1
  ext c
  exact ⟨positiveWitnesses_transport e he,positiveWitnesses_transport e.symm he.symm⟩

private theorem coveringWitnesses_transport (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) {c : Cardinal.{u}}
    (h : ∃ C : Set (Set X), Cardinal.mk C = c ∧ (∀ s ∈ C, μ s = 0) ∧ ⋃₀ C = univ) :
    ∃ C : Set (Set Y), Cardinal.mk C = c ∧ (∀ s ∈ C, ν s = 0) ∧ ⋃₀ C = univ := by
  obtain ⟨C,hc,hnull,hcover⟩ := h
  let img (s : Set X) : Set Y := e '' s
  have hinj : Function.Injective img := e.injective.image_injective
  refine ⟨img '' C,(Cardinal.mk_image_eq hinj).trans hc,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact (nullGap_measure_image e he s).trans (hnull s hs)
  · apply Set.eq_univ_of_forall
    intro y
    have hmem : e.symm y ∈ ⋃₀ C := hcover.symm ▸ mem_univ (e.symm y)
    obtain ⟨s,hs,hx⟩ := mem_sUnion.mp hmem
    exact mem_sUnion.mpr ⟨img s,mem_image_of_mem img hs,⟨e.symm y,hx,e.apply_symm_apply y⟩⟩

theorem nullIdealCovering_congr (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) : nullIdealCovering μ = nullIdealCovering ν := by
  unfold nullIdealCovering
  congr 1
  ext c
  exact ⟨coveringWitnesses_transport e he,coveringWitnesses_transport e.symm he.symm⟩

end LeanPapers.DirectSums.Risk

namespace LeanPapers.DirectSums.Risk.StandardCircle

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- Lebesgue measure on a unit interval represented by its subtype. -/
abbrev lebesgueUnit : Measure (Ioc (0:ℝ) (0+1)) := Measure.comap Subtype.val volume

def circleLebesgueUnitEquiv : G ≃ᵐ Ioc (0:ℝ) (0+1) :=
  AddCircle.measurableEquivIoc (1:ℝ) 0

theorem circleLebesgueUnitEquiv_preserving : MeasurePreserving circleLebesgueUnitEquiv haar lebesgueUnit :=
  AddCircle.measurePreserving_equivIoc (1:ℝ) (a := 0)

theorem haar_nullIdeal_eq_lebesgueUnit :
    nullIdealUniformity haar = nullIdealUniformity lebesgueUnit ∧
      nullIdealCovering haar = nullIdealCovering lebesgueUnit :=
  ⟨nullIdealUniformity_congr circleLebesgueUnitEquiv circleLebesgueUnitEquiv_preserving,
   nullIdealCovering_congr circleLebesgueUnitEquiv circleLebesgueUnitEquiv_preserving⟩

theorem circleAsymptoticSeparation_of_lebesgueUnitGap (a : Weights)
    (hGap : nullIdealUniformity lebesgueUnit < nullIdealCovering lebesgueUnit) :
    CircleAsymptoticSeparation a := by
  apply circleAsymptoticSeparation_of_haarGap
  rw [haar_nullIdeal_eq_lebesgueUnit.1,haar_nullIdeal_eq_lebesgueUnit.2]
  exact hGap

end LeanPapers.DirectSums.Risk.StandardCircle
