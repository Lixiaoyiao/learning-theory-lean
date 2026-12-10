import A4NamedCircleGroupedNativePoints
import A4NamedCircleGroupedTrainingBorel
import A4NamedCircleIIDNativeSectionsBorel

/-! All jointly measurable native matrix sections are events of the
original grouped training decoder's actual Borel algebra. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers A4Probability A4Borel A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def groupedBasis (r n : ℕ) : Set (Set (Fin r → Fin n → Input)) :=
  ⋃ i : Fin r, (fun U : Set (Fin n → Input) => (fun z : Fin r → Fin n → Input => z i) ⁻¹' U) ''
    {U | MeasurableSet U}

private theorem groupedBasis_generate (r n : ℕ) :
    MeasurableSpace.generateFrom (groupedBasis r n) = (inferInstance : MeasurableSpace (Fin r → Fin n → Input)) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    intro W hW
    obtain ⟨i,hi⟩ := mem_iUnion.mp hW
    obtain ⟨U,hU,rfl⟩ := hi
    exact (show MeasurableSet U from hU).preimage (measurable_pi_apply i)
  · change (⨆ i : Fin r, (inferInstance : MeasurableSpace (Fin n → Input)).comap
      (fun z : Fin r → Fin n → Input => z i)) ≤ _
    apply iSup_le
    intro i W hW
    obtain ⟨U,hU,rfl⟩ := hW
    exact MeasurableSpace.measurableSet_generateFrom (mem_iUnion.mpr ⟨i,U,hU,rfl⟩)

set_option maxHeartbeats 1600000 in
private theorem groupedCoordinateSection_mem {I : Type} (r n : ℕ) (i : Fin r)
    (U : Set (Fin n → Input)) (hU : MeasurableSet U) :
    (⊤ : B I) ≤ (markedCircleGroupedNativePoints I r n).event
      ⟨Prod.snd ⁻¹' ((fun z : Fin r → Fin n → Input => z i) ⁻¹' U),
        (hU.preimage (measurable_pi_apply i)).preimage measurable_snd⟩ ∈ᴮ markedCircleProductTrainBorel I r n := by
  let X := markedCircleIIDCarrier I n
  let Y := markedCircleProductTrainCarrier I r n
  let σ := namedIidCylinderSigma n X (circleTaggedBorel I 3)
  let P := markedCircleGroupedNativePoints I r n
  let P₀ := markedCircleIIDNativePoints I n
  let Ev : DecoderImageSectionData I (Fin n → Input) := ⟨Prod.snd ⁻¹' U,hU.preimage measurable_snd⟩
  let E : DecoderImageSectionData I (Fin r → Fin n → Input) :=
    ⟨Prod.snd ⁻¹' ((fun z : Fin r → Fin n → Input => z i) ⁻¹' U),
        (hU.preimage (measurable_pi_apply i)).preimage measurable_snd⟩
  let C (j : Fin r) := if j = i then P₀.event Ev else X
  have hσ : (⊤ : B I) ≤ sigmaFamilyValue X σ := namedIidCylinderSigma_sigma n _ _
  have hX := sigmaFamilyValue_ambient hσ
  have hC (j : Fin r) : (⊤ : B I) ≤ C j ∈ᴮ σ := by
    by_cases hj : j = i
    · simpa only [C,if_pos hj] using (markedCircleIIDNativeSection_borel n Ev)
    · simpa only [C,if_neg hj] using hX
  have hSub (j : Fin r) := sigmaEvent_subset hσ (hC j)
  have hY : Y = namedIidCarrier r X := circleTupleCarrier_eq_namedIidCarrier X r
  have hCyl : (⊤ : B I) ≤ namedIidCylinderEvent r Y C =ᴮ namedIidCylinder r C := by
    rw [hY]
    exact namedIidCylinderEvent_eq r X C hSub
  have hNamed : (⊤ : B I) ≤ namedIidCylinder r C ∈ᴮ namedIidCylinderSigma r Y σ :=
    bSet.mem_congr hCyl bSet.bv_refl (namedIidCylinder_mem_namedIidCylinderSigma r Y σ C hC)
  have hEvent : (⊤ : B I) ≤ P.event E =ᴮ namedIidCylinder r C := by
    apply P.event_eq_of_readings (P.event_subset E) ?_
    · intro f
      rw [top_inf_eq,top_inf_eq,P.event_mem]
      let z (j : Fin r) := P₀.point ⟨fun ω => f.val ω j,(measurable_pi_apply j).comp f.property⟩
      change NamedNativePoints.sectionTest E f = (circleTupleName r z ∈ᴮ namedIidCylinder r C)
      rw [circleTupleName_eq_atomicTupleName,namedIidCylinder_mem_tuple]
      have he : (⨅ j, z j ∈ᴮ C j) = (z i ∈ᴮ P₀.event Ev) := by
        apply le_antisymm
        · simpa only [C,if_pos rfl] using (iInf_le (fun j => z j ∈ᴮ C j) i)
        · apply le_iInf
          intro j
          by_cases hj : j = i
          · subst j
            simp only [C,if_pos rfl]
            exact le_rfl
          · simpa only [C,if_neg hj] using (le_top.trans (P₀.typed
              ⟨fun ω => f.val ω j,(measurable_pi_apply j).comp f.property⟩) : (z i ∈ᴮ P₀.event Ev) ≤ _)
      rw [he,P₀.event_mem]
      rfl
    · change (⊤ : B I) ≤ namedIidCylinder r C ⊆ᴮ Y
      rw [hY]
      exact namedIidCylinder_subset_carrier r X C hSub
  exact bSet.mem_congr (bSet.bv_symm hEvent) bSet.bv_refl hNamed

theorem markedCircleGroupedNativeSection_borel {I : Type} (r n : ℕ)
    (E : DecoderImageSectionData I (Fin r → Fin n → Input)) :
    (⊤ : B I) ≤ (markedCircleGroupedNativePoints I r n).event E ∈ᴮ markedCircleProductTrainBorel I r n := by
  apply (markedCircleGroupedNativePoints I r n).event_mem_of_nativeBasis
    _ (groupedBasis r n) (namedIidCylinderSigma_sigma _ _ _) (groupedBasis_generate r n) _ E
  intro W hW hS
  obtain ⟨i,hi⟩ := mem_iUnion.mp hW
  obtain ⟨U,hU,rfl⟩ := hi
  exact groupedCoordinateSection_mem r n i U hU

#print axioms markedCircleGroupedNativeSection_borel
end A4MarkedCircle

