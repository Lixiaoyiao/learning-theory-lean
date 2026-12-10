import A4NamedCircleSectionsBorel
import A4NamedFunctionPreimageBorel

/-! The exact target graphs of the marked-circle witness form a
nonempty internal class of Borel-measurable functions. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers A4CH A4Borel
open Set MeasureTheory Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem markedCircleTargetFunction_typed {I : Type} {Γ : B I} (T t : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) :
    Γ ≤ bSet.is_function (markedCircleInputCarrier I) (markedCircleLabelCarrier I) (markedCircleTargetFunction T t) :=
  namedEvaluationFiber_is_function (markedCircleTargetCarrier T) (markedCircleInputCarrier I) (markedCircleLabelCarrier I)
    (markedCircleEvaluationGraph T) t (le_top.trans (markedCircleEvaluationGraph_is_function T hT)) ht

set_option maxHeartbeats 1500000 in
private theorem markedCircleTargetFunction_preimage_test {I : Type} {Γ : B I} (T t : Name I) (a : ℕ ⊕ ℚ)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) :
    Γ ≤ namedPreimage (markedCircleTargetFunction T t) (markedCircleInputCarrier I) (circleTaggedTest I 4 a)
      ∈ᴮ circleTaggedBorel I 3 := by
  obtain ⟨g,hg,he⟩ := namedCircleTarget_reading T t hT ht
  let X := markedCircleInputCarrier I
  let Y := markedCircleLabelCarrier I
  let F := markedCircleTargetFunction T t
  let V := circleTaggedTest I 4 a
  let P := namedPreimage F X V
  let eval (z : Sample I × Input) := nativeCircleLabel (g z.1,z.2)
  have hEval : Measurable eval := nativeCircleLabel_measurable.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  let E : CircleSectionData I 3 :=
    ⟨eval ⁻¹' nativeTaggedCircleTest 4 a,(nativeTaggedCircleTest_measurable 4 a).preimage hEval⟩
  have hp : Γ ≤ P =ᴮ namedCircleSection E := by
    apply namedCircleEvent_eq_of_readings 3 P (namedCircleSection E)
    · unfold P namedPreimage
      exact bSet.subset.mk_subset
    · exact le_top.trans (namedCircleSection_subset E)
    intro x hx
    let Y' (ω : Sample I) := nativeCircleLabel (g ω,x ω)
    let hY := nativeCircleLabel_measurable.comp (hg.prodMk hx)
    let v := namedCircleDatum Y' hY
    let u := namedCircleDatum x hx
    have hU : Γ ≤ u ∈ᴮ X := le_top.trans (namedCircleDatum_mem x hx)
    have hV : Γ ≤ v ∈ᴮ Y := le_top.trans (namedCircleDatum_mem Y' hY)
    let S : Name I := {∅}
    have hs : Γ ≤ (∅ : Name I) ∈ᴮ S := bSet.mem_singleton_of_eq bSet.bv_refl
    have hTagged : Γ ≤ bSet.pair (bSet.pair (namedCircleDatum g hg) (bSet.pair ∅ u)) v
        ∈ᴮ markedCircleLabelGraph T S :=
      markedCircleLabelGraph_measured_value T S ∅ g x hg hx (bSet.mem_congr he bSet.bv_refl ht) hs
    have hAt : Γ ≤ bSet.pair (bSet.pair t (bSet.pair ∅ u)) v ∈ᴮ markedCircleLabelGraph T S :=
      bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm he) bSet.bv_refl) bSet.bv_refl)
        bSet.bv_refl hTagged
    have hFun : Γ ≤ bSet.is_func F :=
      (markedCircleTargetFunction_typed T t hT ht).trans (inf_le_left.trans inf_le_left)
    have hGu : Γ ≤ bSet.pair u v ∈ᴮ F :=
      ((le_inf le_rfl hAt).trans_eq (markedCircleTargetFunction_eval T S t ∅ u v ht hs hU hV).symm).trans inf_le_right
    rw [show Γ ⊓ (u ∈ᴮ P) = Γ ⊓ (v ∈ᴮ V) from namedPreimage_value_on hFun hU hGu]
    change Γ ⊓ (namedCircleDatum Y' hY ∈ᴮ circleTaggedTest I 4 a) =
      Γ ⊓ (namedCircleDatum x hx ∈ᴮ namedCircleSection E)
    rw [namedCircleDatum_test,namedCircleSection_mem_reading]
    rfl
  exact bSet.mem_congr (bSet.bv_symm hp) bSet.bv_refl (le_top.trans (namedCircleSection_mem_borel E))

set_option maxHeartbeats 1500000 in
theorem markedCircleTargetFunction_borel {I : Type} {Γ : B I} (T t : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T) :
    Γ ≤ conceptMeasurableValue (markedCircleTargetFunction T t) (markedCircleInputCarrier I)
      (circleTaggedBorel I 3) (circleTaggedBorel I 4) := by
  let X := markedCircleInputCarrier I
  let C := circleTaggedGenerators I 4
  let F := markedCircleTargetFunction T t
  let enum := circleTaggedEnumeration I 4
  have hσ : Γ ≤ sigmaFamilyValue X (circleTaggedBorel I 3) :=
    le_top.trans (generatedBorelName_sigmaFamily _ _)
  apply conceptMeasurableValue_of_generatedPreimages (markedCircleTargetFunction_typed T t hT ht) hσ bSet.image_subset
  intro U
  let D := Γ ⊓ (U ∈ᴮ C)
  have hNat := (bSet.mem_image_iff.mp (inf_le_right : D ≤ U ∈ᴮ C)).2
  rw [omega_indexed_exists _ bSet.B_ext_pair_mem_left] at hNat
  refine (le_inf le_rfl hNat).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro n
  let test (m : ℕ) : ℕ ⊕ ℚ := (Encodable.decode m).getD (.inl 0)
  let events : ℕ → Name I := fun m => circleTaggedTest I 4 (test m)
  have hG : (⊤ : B I) ≤ bSet.is_func enum := namedNaturalSequence_functional events
  have hValue : (⊤ : B I) ≤ bSet.pair (bSet.of_nat n) (events n) ∈ᴮ enum := namedNaturalSequence_pair events n
  have he : D ⊓ (bSet.pair (bSet.of_nat n) U ∈ᴮ enum) ≤ U =ᴮ events n :=
    bSet.eq_of_is_func_of_eq (le_top.trans hG) bSet.bv_refl inf_le_right (le_top.trans hValue)
  exact bSet.mem_congr (bSet.bv_symm (namedBorelPreimage_congr F X he)) bSet.bv_refl
    (markedCircleTargetFunction_preimage_test T t (test n) hT (inf_le_left.trans (inf_le_left.trans ht)))

/-- The marked-circle witness's actual function targets satisfy the
same first-order Borel concept-class field as the CH comparison. -/
theorem markedCircleFunctionalTargets_borelFormula {I : Type} (T : Name I)
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) :
    (⊤ : B I) ≤ boolean_realize_bounded_formula (S := V (B I))
      (.cons (markedCircleFunctionalTargets T) (.cons (markedCircleInputCarrier I)
        (.cons (markedCircleLabelCarrier I) (.cons (circleTaggedBorel I 3) (.cons (circleTaggedBorel I 4) .nil)))))
      borelConceptClassFormula .nil := by
  rw [borelConceptClassFormula_realize]
  refine le_inf (markedCircleFunctionalTargets_nonempty T hT) (le_iInf fun h => ?_)
  rw [← _root_.deduction]
  let D := (⊤ : B I) ⊓ (h ∈ᴮ markedCircleFunctionalTargets T)
  obtain ⟨t,ht,he⟩ := markedCircleFunctionalTargets_exists_index T h (inf_le_right : D ≤ _)
  have hFun : D ≤ bSet.is_function (markedCircleInputCarrier I) (markedCircleLabelCarrier I) h :=
    bSet.mem_functions_iff.mp
      (bSet.mem_of_mem_subset (markedCircleFunctionalTargets_subset T) (inf_le_right : D ≤ _))
  have hB := markedCircleTargetFunction_borel T t hT ht
  exact le_inf hFun ((le_inf (bSet.bv_symm he) hB).trans (conceptMeasurable_ext _ _ _ _ _))

#print axioms markedCircleTargetFunction_borel
#print axioms markedCircleFunctionalTargets_borelFormula

end A4MarkedCircle

