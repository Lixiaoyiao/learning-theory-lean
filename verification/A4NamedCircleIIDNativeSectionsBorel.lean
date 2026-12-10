import A4NamedCircleIIDNativePoints
import A4NamedCircleSectionsBorel
import A4NamedDecoderSectionBorel
import A4CHNamedTrainingProductRecordBijection

/-! The native basis of finite marked-circle tuples is given by one
coordinate of the original circle basis. Jointly measurable native
sections therefore give events in the actual IID cylinder sigma algebra. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers A4Probability A4Borel A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def iidCoordinateTest (r : ℕ) (i : Fin r) (a : ℕ ⊕ ℚ) : Set (Fin r → Input) :=
  (fun v => v i) ⁻¹' nativeTaggedCircleTest 3 a

private def iidNativeBasis (r : ℕ) : Set (Set (Fin r → Input)) :=
  range (fun p : Fin r × (ℕ ⊕ ℚ) => iidCoordinateTest r p.1 p.2)

private theorem iidNativeBasis_generate (r : ℕ) :
    MeasurableSpace.generateFrom (iidNativeBasis r) = (inferInstance : MeasurableSpace (Fin r → Input)) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨⟨i,a⟩,rfl⟩
    exact (nativeTaggedCircleTest_measurable 3 a).preimage (measurable_pi_apply i)
  · change (⨆ i : Fin r, (inferInstance : MeasurableSpace Input).comap (fun v : Fin r → Input => v i)) ≤ _
    apply iSup_le
    intro i
    change (inferInstance : MeasurableSpace (Fin 3 × G)).comap (fun v : Fin r → Input => v i) ≤ _
    rw [← nativeTaggedCircleTests_generate,MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨a,rfl⟩ := hA
    exact MeasurableSpace.measurableSet_generateFrom
      (show iidCoordinateTest r i a ∈ iidNativeBasis r from ⟨(i,a),rfl⟩)

private theorem tupleName_eq_atomic {I : Type} (r : ℕ) (f : Fin r → Name I) :
    circleTupleName r f = atomicTupleName r f := by
  induction r with
  | zero => rfl
  | succ n ih => exact congrArg (bSet.pair (f 0)) (ih (f ∘ Fin.succ))

set_option maxHeartbeats 1350000 in
private theorem iidCoordinateSection_mem {I : Type} (r : ℕ) (i : Fin r) (a : ℕ ⊕ ℚ)
    (hS : MeasurableSet (iidCoordinateTest r i a)) :
    (⊤ : B I) ≤ (markedCircleIIDNativePoints I r).event
      ⟨Prod.snd ⁻¹' iidCoordinateTest r i a,hS.preimage measurable_snd⟩ ∈ᴮ
      namedIidCylinderSigma r (markedCircleIIDCarrier I r) (circleTaggedBorel I 3) := by
  let X := markedCircleInputCarrier I
  let Y := markedCircleIIDCarrier I r
  let σ := circleTaggedBorel I 3
  let P := markedCircleIIDNativePoints I r
  let E : DecoderImageSectionData I (Fin r → Input) := ⟨Prod.snd ⁻¹' iidCoordinateTest r i a,hS.preimage measurable_snd⟩
  let C : Fin r → Name I := fun j => if j = i then circleTaggedTest I 3 a else X
  have hX : (⊤ : B I) ≤ X ∈ᴮ σ := sigmaFamilyValue_ambient (generatedBorelName_sigmaFamily _ _)
  have hC (j : Fin r) : (⊤ : B I) ≤ C j ∈ᴮ σ := by
    by_cases h : j = i
    · simpa only [C,if_pos h] using (circleTaggedTest_borel (Γ := (⊤ : B I)) 3 a)
    · simpa only [C,if_neg h] using hX
  have hSub (j : Fin r) : (⊤ : B I) ≤ C j ⊆ᴮ X :=
    sigmaEvent_subset (generatedBorelName_sigmaFamily _ _) (hC j)
  have hCyl : (⊤ : B I) ≤ namedIidCylinderEvent r Y C =ᴮ namedIidCylinder r C := by
    unfold Y
    rw [show markedCircleIIDCarrier I r = namedIidCarrier r X from circleTupleCarrier_eq_namedIidCarrier _ _]
    exact namedIidCylinderEvent_eq r X C hSub
  have hNamed : (⊤ : B I) ≤ namedIidCylinder r C ∈ᴮ namedIidCylinderSigma r Y σ :=
    bSet.mem_congr hCyl bSet.bv_refl (namedIidCylinder_mem_namedIidCylinderSigma r Y σ C hC)
  have hEvent : (⊤ : B I) ≤ P.event E =ᴮ namedIidCylinder r C := by
    apply P.event_eq_of_readings (P.event_subset E) ?_
    · intro f
      rw [top_inf_eq,top_inf_eq,P.event_mem]
      let z (j : Fin r) := namedCircleDatum (fun ω => f.val ω j) ((measurable_pi_apply j).comp f.property)
      change NamedNativePoints.sectionTest E f = (circleTupleName r z ∈ᴮ namedIidCylinder r C)
      rw [tupleName_eq_atomic,namedIidCylinder_mem_tuple]
      have hi (b : Fin r) (hb : b ≠ i) : (z b ∈ᴮ C b) = (⊤ : B I) := by
        simp only [C,if_neg hb]
        exact top_le_iff.mp (namedCircleDatum_mem _ _)
      have he : (⨅ j, z j ∈ᴮ C j) = (z i ∈ᴮ circleTaggedTest I 3 a) := by
        apply le_antisymm
        · simpa only [C,if_pos rfl] using (iInf_le (fun j => z j ∈ᴮ C j) i)
        · apply le_iInf
          intro j
          by_cases h : j = i
          · subst j
            simp only [C,if_pos rfl]
            exact le_rfl
          · rw [hi j h]
            exact le_top
      rw [he]
      exact (namedCircleDatum_test _ _ a).symm
    · change (⊤ : B I) ≤ namedIidCylinder r C ⊆ᴮ markedCircleIIDCarrier I r
      rw [show markedCircleIIDCarrier I r = namedIidCarrier r X from circleTupleCarrier_eq_namedIidCarrier _ _]
      exact namedIidCylinder_subset_carrier r X C hSub
  exact bSet.mem_congr (bSet.bv_symm hEvent) bSet.bv_refl hNamed

/-- The actual named event of every jointly measurable native tuple section
belongs to the full Borel algebra of the old IID sampler. -/
theorem markedCircleIIDNativeSection_borel {I : Type} (r : ℕ)
    (E : DecoderImageSectionData I (Fin r → Input)) :
    (⊤ : B I) ≤ (markedCircleIIDNativePoints I r).event E ∈ᴮ
      namedIidCylinderSigma r (markedCircleIIDCarrier I r) (circleTaggedBorel I 3) := by
  apply (markedCircleIIDNativePoints I r).event_mem_of_nativeBasis
    _ (iidNativeBasis r) (namedIidCylinderSigma_sigma _ _ _) (iidNativeBasis_generate r) _ E
  rintro _ ⟨⟨i,a⟩,rfl⟩ hS
  exact iidCoordinateSection_mem r i a hS

#print axioms markedCircleIIDNativeSection_borel

end A4MarkedCircle
