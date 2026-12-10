import A4NamedDecoderProjection
import A4NamedCircleSections

/-! Model names of native sections for arbitrary represented
standard Borel carriers. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4CH Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4Probability

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

abbrev MeasureReading (I X : Type) [MeasurableSpace X] :=
  {f : Sample I → X // Measurable f}

/-- Exact native readings of the points of a named carrier. Coverage is
local on Boolean conditions and does not require fixed ground points. -/
structure NamedNativePoints (I X : Type) [MeasurableSpace X] [MeasurableEq X] where
  carrier : Name I
  point : MeasureReading I X → Name I
  typed : ∀ f, (⊤ : B I) ≤ point f ∈ᴮ carrier
  point_eq : ∀ f g : MeasureReading I X,
    (point f =ᴮ point g) = (ofSet {ω | f.val ω = g.val ω}
      (measurableSet_eq_fun f.property g.property) : B I)
  cover : ∀ z : Name I, (z ∈ᴮ carrier) ≤ ⨆ f, z =ᴮ point f

namespace NamedNativePoints

variable {I X : Type} [MeasurableSpace X] [MeasurableEq X]

def sectionTest (E : DecoderImageSectionData I X) (f : MeasureReading I X) : B I :=
  ofSet ((fun ω => (ω,f.val ω)) ⁻¹' E.val) (E.property.preimage (measurable_id.prodMk f.property))

/-- Actual name of a jointly measurable native section. -/
def event (P : NamedNativePoints I X) (E : DecoderImageSectionData I X) : Name I :=
  bSet.mk (MeasureReading I X) P.point (sectionTest E)

theorem event_mem (P : NamedNativePoints I X) (E : DecoderImageSectionData I X) (f : MeasureReading I X) :
    (P.point f ∈ᴮ P.event E) = sectionTest E f := by
  rw [bSet.mem_unfold]
  change (⨆ g : MeasureReading I X, sectionTest E g ⊓ (P.point f =ᴮ P.point g)) = _
  apply le_antisymm _ (le_iSup_of_le f (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  intro g
  rw [P.point_eq]
  unfold sectionTest
  rw [← ofSet_inter]
  exact (ofSet_le_iff _ _).mpr (ae_of_all _ fun ω h => by
    change (ω,g.val ω) ∈ E.val ∧ f.val ω = g.val ω at h
    change (ω,f.val ω) ∈ E.val
    rw [h.2]
    exact h.1)

theorem event_subset (P : NamedNativePoints I X) (E : DecoderImageSectionData I X) :
    (⊤ : B I) ≤ P.event E ⊆ᴮ P.carrier := by
  rw [bSet.subset_unfold]
  apply le_iInf
  intro f
  rw [← _root_.deduction]
  exact le_top.trans (P.typed f)

theorem event_eq_of_readings (P : NamedNativePoints I X) {Γ : B I} {U V : Name I}
    (hU : Γ ≤ U ⊆ᴮ P.carrier) (hV : Γ ≤ V ⊆ᴮ P.carrier)
    (h : ∀ f, Γ ⊓ (P.point f ∈ᴮ U) = Γ ⊓ (P.point f ∈ᴮ V)) :
    Γ ≤ U =ᴮ V := by
  have step {U V : Name I} (hU : Γ ≤ U ⊆ᴮ P.carrier)
      (h : ∀ f, Γ ⊓ (P.point f ∈ᴮ U) ≤ Γ ⊓ (P.point f ∈ᴮ V)) : Γ ≤ U ⊆ᴮ V := by
    apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ U)
    have hz : D ≤ z ∈ᴮ P.carrier := bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
    refine (le_inf le_rfl (hz.trans (P.cover z))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro f
    have he : D ⊓ (z =ᴮ P.point f) ≤ z =ᴮ P.point f := inf_le_right
    have hIn := bSet.mem_congr he bSet.bv_refl (inf_le_left.trans inf_le_right)
    have hOut : D ⊓ (z =ᴮ P.point f) ≤ P.point f ∈ᴮ V :=
      ((le_inf (inf_le_left.trans inf_le_left) hIn).trans (h f)).trans inf_le_right
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hOut
  exact bSet.subset_ext (step hU (fun f => (h f).le)) (step hV (fun f => (h f).ge))

end NamedNativePoints

#print axioms NamedNativePoints.event_mem
#print axioms NamedNativePoints.event_eq_of_readings

end A4Probability

