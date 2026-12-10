import A4NamedCircleBorelPresentation

/-! Jointly measurable native sections as actual event names on the
marked-circle input or output carrier. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers A4CH
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

abbrev CircleSectionData (I : Type) (k : ℕ) :=
  {E : Set (Sample I × (Fin k × G)) // MeasurableSet E}

private abbrev CircleReading (I : Type) (k : ℕ) :=
  {f : Sample I → Fin k × G // Measurable f}

def readCircleSection {I : Type} {k : ℕ} (E : CircleSectionData I k) (f : CircleReading I k) : B I :=
  ofSet ((fun ω => (ω,f.val ω)) ⁻¹' E.val) (E.property.preimage (measurable_id.prodMk f.property))

/-- Actual named set of marked points with the specified measurable
section condition. The points may be arbitrary mixed names. -/
def namedCircleSection {I : Type} {k : ℕ} (E : CircleSectionData I k) : Name I :=
  bSet.mk (CircleReading I k) (fun f => namedCircleDatum f.val f.property) (readCircleSection E)

theorem namedCircleSection_mem_reading {I : Type} {k : ℕ} (E : CircleSectionData I k)
    (f : Sample I → Fin k × G) (hf : Measurable f) :
    (namedCircleDatum f hf ∈ᴮ namedCircleSection E) = readCircleSection E ⟨f,hf⟩ := by
  rw [bSet.mem_unfold]
  change (⨆ g : CircleReading I k, readCircleSection E g ⊓
    (namedCircleDatum f hf =ᴮ namedCircleDatum g.val g.property)) = _
  apply le_antisymm _ (le_iSup_of_le ⟨f,hf⟩ (le_inf le_rfl bSet.bv_refl))
  apply iSup_le
  intro g
  rw [namedCircleDatum_equality]
  unfold readCircleSection
  rw [← ofSet_inter]
  exact (ofSet_le_iff _ _).mpr (ae_of_all _ fun ω h => by
    change (ω,g.val ω) ∈ E.val ∧ f ω = g.val ω at h
    change (ω,f ω) ∈ E.val
    rw [h.2]
    exact h.1)

theorem namedCircleSection_subset {I : Type} {k : ℕ} (E : CircleSectionData I k) :
    (⊤ : B I) ≤ namedCircleSection E ⊆ᴮ circleTaggedCarrier I k := by
  rw [bSet.subset_unfold]
  apply le_iInf
  intro f
  rw [← _root_.deduction]
  exact le_top.trans (namedCircleDatum_mem f.val f.property)

private theorem namedCircleReading_bands {I : Type} {Γ : B I} {k : ℕ} {z : Name I}
    (hz : Γ ≤ z ∈ᴮ circleTaggedCarrier I k) :
    Γ ≤ ⨆ f : CircleReading I k, z =ᴮ namedCircleDatum f.val f.property := by
  obtain ⟨t,ht,p,hp,he⟩ := bSet.mem_prod_iff₂.mp hz
  obtain ⟨f,hf,hF⟩ := exists_circleParamReading hp
  have hTag : Γ ≤ ⨆ i : Fin k, t =ᴮ bSet.of_nat i.val := by
    rw [bSet.mem_unfold] at ht
    exact ht.trans (iSup_le fun i => le_iSup_of_le i inf_le_right)
  refine (le_inf le_rfl hTag).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  let g : CircleReading I k := ⟨fun ω => (i,f ω),measurable_const.prodMk hf⟩
  apply le_iSup_of_le g
  exact bSet.bv_trans (inf_le_left.trans he) (bSet.bv_trans
    (bSet.pair_congr inf_le_right (inf_le_left.trans hF))
    (bSet.bv_symm (le_top.trans (namedCircleDatum_constantTag i f hf))))

/-- Equal membership at all native readings identifies the actual
event names on every named condition, including all mixed points. -/
theorem namedCircleEvent_eq_of_readings {I : Type} {Γ : B I} (k : ℕ) (U V : Name I)
    (hU : Γ ≤ U ⊆ᴮ circleTaggedCarrier I k) (hV : Γ ≤ V ⊆ᴮ circleTaggedCarrier I k)
    (h : ∀ (f : Sample I → Fin k × G) (hf : Measurable f),
      Γ ⊓ (namedCircleDatum f hf ∈ᴮ U) = Γ ⊓ (namedCircleDatum f hf ∈ᴮ V)) : Γ ≤ U =ᴮ V := by
  have one {U V : Name I} (hU : Γ ≤ U ⊆ᴮ circleTaggedCarrier I k)
      (h : ∀ (f : Sample I → Fin k × G) (hf : Measurable f),
        Γ ⊓ (namedCircleDatum f hf ∈ᴮ U) ≤ Γ ⊓ (namedCircleDatum f hf ∈ᴮ V)) :
      Γ ≤ U ⊆ᴮ V := by
    apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ U)
    have hz : D ≤ z ∈ᴮ circleTaggedCarrier I k := bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
    refine (le_inf le_rfl (namedCircleReading_bands hz)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro f
    have he : D ⊓ (z =ᴮ namedCircleDatum f.val f.property) ≤ z =ᴮ namedCircleDatum f.val f.property := inf_le_right
    have hIn := bSet.mem_congr he bSet.bv_refl (inf_le_left.trans inf_le_right)
    have hOut : D ⊓ (z =ᴮ namedCircleDatum f.val f.property) ≤ namedCircleDatum f.val f.property ∈ᴮ V :=
      ((le_inf (inf_le_left.trans inf_le_left) hIn).trans (h f.val f.property)).trans inf_le_right
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hOut
  exact bSet.subset_ext (one hU fun f hf => (h f hf).le) (one hV fun f hf => (h f hf).ge)

#print axioms namedCircleSection_mem_reading
#print axioms namedCircleEvent_eq_of_readings

end A4MarkedCircle

