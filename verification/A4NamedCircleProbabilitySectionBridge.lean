import A4NamedCircleProbabilityIID

/-! A measurable event represented in the named pushforward graph receives
the exact section probability of the native marginal or IID law. -/

open LeanPapers.DirectSums.Risk A4Probability A4RationalCovers
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- Pull a measurable section family back to named binary sample events. -/
def decoderSectionData {I X : Type} [MeasurableSpace X] (decode : Stream → X) (hd : Measurable decode)
    (E : Set (Sample I × X)) (hE : MeasurableSet E) : SectionData I :=
  ⟨(fun z : Sample I × Stream => (z.1,decode z.2)) ⁻¹' E,
    hE.preimage (measurable_fst.prodMk (hd.comp measurable_snd))⟩

/-- The named probability of a measurable pullback section is the actual
native section probability, with no dependence on the decoder realization. -/
theorem decoderSectionProbability_eq_native {I X : Type} [MeasurableSpace X] (D : Measure X)
    [SFinite D] (decode : Stream → X) (hd : MeasurePreserving decode fairBinaryRealMeasure D)
    (E : Set (Sample I × X)) (hE : MeasurableSet E) :
    let B := decoderSectionData decode hd.measurable E hE
    namedBinarySectionProbability B.val B.property =
      measurableRationalCutName (fun ω => D.real (Prod.mk ω ⁻¹' E))
        (measurable_measure_prodMk_left hE).ennreal_toReal := by
  dsimp only
  unfold namedBinarySectionProbability
  congr 1
  funext ω
  have hS : MeasurableSet (Prod.mk ω ⁻¹' E) := hE.preimage (measurable_const.prodMk measurable_id)
  change fairBinaryRealMeasure.real (decode ⁻¹' (Prod.mk ω ⁻¹' E)) = D.real (Prod.mk ω ⁻¹' E)
  rw [measureReal_def,measureReal_def,← Measure.map_apply hd.measurable hS,hd.map_eq]

/-- If a named event has the indicated measurable Borel pullback, the actual
typed probability graph contains its native probability value. -/
theorem binaryPushforwardProbabilityGraph_of_borel_section {I : Type} {Γ : Algebra I}
    (target decoder S : Name I) (E : SectionData I)
    (hSub : Γ ≤ S ⊆ᴮ target)
    (hB : Γ ≤ binaryDecoderPreimage decoder S ∈ᴮ binaryBorel I)
    (hE : Γ ≤ binaryDecoderPreimage decoder S =ᴮ namedBinarySection E.val E.property) :
    Γ ≤ bSet.pair S (namedBinarySectionProbability E.val E.property) ∈ᴮ
      binaryPushforwardCompletedProbabilityGraph target decoder := by
  let p := namedBinarySectionProbability E.val E.property
  have hOld : Γ ≤ bSet.pair (binaryDecoderPreimage decoder S) p ∈ᴮ measuredSectionProbabilityGraph I :=
    bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hE) bSet.bv_refl) bSet.bv_refl
      (le_top.trans (measuredSectionProbabilityGraph_mem E))
  have hBinary : Γ ≤ binaryDecoderPreimage decoder S ∈ᴮ binaryCompletedFamily I :=
    bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_completed I)) hB
  have hS : Γ ≤ S ∈ᴮ binaryPushforwardCompletedFamily target decoder :=
    (le_inf hSub hBinary).trans_eq (binaryPushforwardCompletedFamily_mem target decoder S).symm
  have hp : (⊤ : Algebra I) ≤ p ∈ᴮ dedekindCutSpace I := by
    rw [dedekindCutSpace_mem_value]
    exact le_inf (bSet.bv_powerset_spec.mp (measurableRationalCutName_subset _ _))
      (namedBinarySectionProbability_isDedekind E.val E.property).ge
  rw [binaryPushforwardCompletedProbabilityGraph_pair]
  exact le_inf (bSet.prod_mem hS (le_top.trans hp)) (completedBinaryProbabilityGraph_extendsBorel hB hOld)

#print axioms decoderSectionProbability_eq_native
#print axioms binaryPushforwardProbabilityGraph_of_borel_section

end A4MarkedCircle
