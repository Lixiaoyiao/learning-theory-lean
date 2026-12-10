import A4NamedCircleBorelLawData
import A4MeasuredSectionProbabilityLaws
import A4CHNamedProbabilityFormulaExactness

/-! The actual marked-circle Borel probability satisfies the full
model-independent first-order law, with its internally coded zero family. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4BooleanReal A4Borel A4CH Set MeasureTheory Filter Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem markedCirclePreimage_empty_exact (I : Type) :
    (⊤ : B I) ≤ markedCirclePreimage (∅ : Name I) =ᴮ (∅ : Name I) := by
  apply namedEvent_eq_of_mem
  intro z
  rw [markedCirclePreimage_mem]
  have hm (y : Name I) : (y ∈ᴮ (∅ : Name I)) = (⊥ : B I) :=
    le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  simp only [hm,bot_inf_eq,inf_bot_eq,iSup_const]

private theorem markedCirclePreimage_full_section (I : Type) :
    (⊤ : B I) ≤ markedCirclePreimage (markedCircleInputCarrier I) =ᴮ
      namedBinarySection (univ : Set (Sample I × Stream)) MeasurableSet.univ := by
  let E : SectionData I := ⟨univ,MeasurableSet.univ⟩
  apply namedBinarySection_eq_of_measuredPoint_membership _ E bSet.preimage_subset
  intro f hf
  rw [top_inf_eq,top_inf_eq]
  change (measurableBinaryName f hf ∈ᴮ markedCirclePreimage (markedCircleInputCarrier I)) =
    (measurableBinaryName f hf ∈ᴮ namedBinarySection (univ : Set (Sample I × Stream)) MeasurableSet.univ)
  rw [show (measurableBinaryName f hf ∈ᴮ markedCirclePreimage (markedCircleInputCarrier I)) =
    (namedMarkedCircleInput (fairMarkedCircle ∘ f)
      (fairMarkedCircle_measurePreserving.measurable.comp hf) ∈ᴮ markedCircleInputCarrier I) from
      markedCirclePreimage_mem_reading _ ⟨f,hf⟩,
    top_le_iff.mp (namedMarkedCircleInput_mem _ _),namedBinarySection_mem_measuredPoint]
  exact ((ofSet_congr (preimage_univ : (fun ω => (ω,f ω)) ⁻¹' (univ : Set (Sample I × Stream)) = univ)
    _ MeasurableSet.univ).trans ofSet_univ).symm

private theorem markedCircleProbabilityGraph_zero (I : Type) :
    (⊤ : B I) ≤ bSet.pair (∅ : Name I) (checkedCut 0) ∈ᴮ markedCircleBorelProbabilityGraph I := by
  have hσ : (⊤ : B I) ≤ sigmaFamilyValue (markedCircleInputCarrier I) (circleTaggedBorel I 3) :=
    generatedBorelName_sigmaFamily _ _
  let E : SectionData I := ⟨∅,MeasurableSet.empty⟩
  have he : (⊤ : B I) ≤ markedCirclePreimage ∅ =ᴮ namedBinarySection E.val E.property :=
    bSet.bv_trans (markedCirclePreimage_empty_exact I) (bSet.bv_symm (namedBinarySection_empty I).ge)
  have h0 : (⊤ : B I) ≤ namedSectionDataProbability E =ᴮ checkedCut 0 := by
    change (⊤ : B I) ≤ namedBinarySectionProbability (∅ : Set (Sample I × Stream)) MeasurableSet.empty =ᴮ checkedCut 0
    rw [(namedBinarySectionProbability_unit I).1]
    simpa only [Rat.cast_zero] using (measurableRationalCut_const_rat (I := I) 0)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl h0) bSet.bv_refl
    (markedCircleBorelProbabilityGraph_of_section ∅ E (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))) he)

private theorem markedCircleProbabilityGraph_one (I : Type) :
    (⊤ : B I) ≤ bSet.pair (markedCircleInputCarrier I) (checkedCut 1) ∈ᴮ markedCircleBorelProbabilityGraph I := by
  have hσ : (⊤ : B I) ≤ sigmaFamilyValue (markedCircleInputCarrier I) (circleTaggedBorel I 3) :=
    generatedBorelName_sigmaFamily _ _
  let E : SectionData I := ⟨univ,MeasurableSet.univ⟩
  have h1 : (⊤ : B I) ≤ namedSectionDataProbability E =ᴮ checkedCut 1 := by
    change (⊤ : B I) ≤ namedBinarySectionProbability (univ : Set (Sample I × Stream)) MeasurableSet.univ =ᴮ checkedCut 1
    rw [(namedBinarySectionProbability_unit I).2]
    simpa only [Rat.cast_one] using (measurableRationalCut_const_rat (I := I) 1)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl h1) bSet.bv_refl
    (markedCircleBorelProbabilityGraph_of_section _ E (sigmaFamilyValue_ambient hσ) (markedCirclePreimage_full_section I))

private theorem nativeSectionMass_bounds {I : Type} (E : SectionData I) :
    (⊤ : B I) ≤ (checkedCut 0 ⊆ᴮ namedSectionDataProbability E) ⊓
      (namedSectionDataProbability E ⊆ᴮ checkedCut 1) := by
  let f := nativeBinarySectionMass E
  let hf := nativeBinarySectionMass_measurable E
  let zero : Sample I → ℝ := fun _ => 0
  let one : Sample I → ℝ := fun _ => 1
  have h0 : (⊤ : B I) ≤ measurableRationalCutName zero measurable_const =ᴮ checkedCut 0 := by
    simpa only [zero,Rat.cast_zero] using (measurableRationalCut_const_rat (I := I) 0)
  have h1 : (⊤ : B I) ≤ measurableRationalCutName one measurable_const =ᴮ checkedCut 1 := by
    simpa only [one,Rat.cast_one] using (measurableRationalCut_const_rat (I := I) 1)
  have hA : MeasurableSet (Set.univ : Set (Sample I)) := MeasurableSet.univ
  have hl := measurableRationalCut_subset_of_le zero f measurable_const hf hA
    (ae_of_all _ fun ω _ => measureReal_nonneg (μ := fairBinaryRealMeasure) (s := Prod.mk ω ⁻¹' E.val))
  have hr := measurableRationalCut_subset_of_le f one hf measurable_const hA
    (ae_of_all _ fun ω _ => measureReal_le_one (μ := fairBinaryRealMeasure) (s := Prod.mk ω ⁻¹' E.val))
  rw [ofSet_univ] at hl hr
  exact le_inf (bSet.bv_rw'' (ϕ := fun V => V ⊆ᴮ namedSectionDataProbability E) h0 hl bSet.B_ext_subset_left)
    (bSet.bv_rw'' (ϕ := fun V => namedSectionDataProbability E ⊆ᴮ V) h1 hr bSet.B_ext_subset_right)

set_option maxHeartbeats 1300000 in
private theorem markedCircleBorelProbabilityGraph_bounds {I : Type} {Γ : B I} {U p : Name I}
    (h : Γ ≤ bSet.pair U p ∈ᴮ markedCircleBorelProbabilityGraph I) :
    Γ ≤ (checkedCut 0 ⊆ᴮ p) ⊓ (p ⊆ᴮ checkedCut 1) := by
  obtain ⟨E,_,he⟩ := markedCircleBorelProbabilityGraph_represents h
  let w := namedSectionDataProbability E
  have hw : Γ ≤ w =ᴮ p := bSet.bv_symm he
  have h0 : Γ ≤ checkedCut 0 ⊆ᴮ w := le_top.trans ((nativeSectionMass_bounds E).trans inf_le_left)
  have h1 : Γ ≤ w ⊆ᴮ checkedCut 1 := le_top.trans ((nativeSectionMass_bounds E).trans inf_le_right)
  exact le_inf (bSet.bv_rw'' hw h0 bSet.B_ext_subset_right) (bSet.bv_rw'' hw h1 bSet.B_ext_subset_left)

set_option maxHeartbeats 1400000 in
private theorem markedCircleBorel_represented_union₂ {I : Type} {Γ : B I} {U V : Name I} {E F : SectionData I}
    (hE : Γ ≤ markedCirclePreimage U =ᴮ namedBinarySection E.val E.property)
    (hF : Γ ≤ markedCirclePreimage V =ᴮ namedBinarySection F.val F.property) :
    Γ ≤ markedCirclePreimage (namedUnion₂ U V) =ᴮ
      namedBinarySection (E.val ∪ F.val) (E.property.union F.property) := by
  let U' : Bool → Name I := fun i => if i then U else V
  let E' : Bool → SectionData I := fun i => if i then E else F
  have hRep (i : Bool) : Γ ≤ markedCirclePreimage (U' i) =ᴮ namedBinarySection (E' i).val (E' i).property := by
    cases i
    · exact hF
    · exact hE
  have hUnion : Γ ≤ namedUnion₂ U V =ᴮ namedIndexedUnion U' := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedUnion₂_mem,namedIndexedUnion_mem,iSup_bool_eq]
    simp [U']
  let U₀ : SectionData I := ⟨⋃ j, (E' j).val,MeasurableSet.iUnion fun j => (E' j).property⟩
  let V₀ : SectionData I := ⟨E.val ∪ F.val,E.property.union F.property⟩
  have hEV : U₀ = V₀ := by
    apply Subtype.ext
    change (⋃ j, (E' j).val) = E.val ∪ F.val
    rw [show (⋃ j, (E' j).val) = ⨆ j : Bool, (E' j).val from rfl,iSup_bool_eq]
    simp [E']
  have hPre : Γ ≤ markedCirclePreimage (namedIndexedUnion U') =ᴮ namedBinarySection U₀.val U₀.property :=
    markedCircleBorel_represented_union U' E' hRep
  rw [hEV] at hPre
  exact bSet.bv_trans (markedCirclePreimage_congr hUnion) hPre

private theorem markedCircleBorelProbabilityGraph_add {I : Type} {Γ : B I} {U V p q r : Name I}
    (hd : Γ ≤ namedDisjointValue U V)
    (hp : Γ ≤ bSet.pair U p ∈ᴮ markedCircleBorelProbabilityGraph I)
    (hq : Γ ≤ bSet.pair V q ∈ᴮ markedCircleBorelProbabilityGraph I)
    (hr : Γ ≤ bSet.pair (namedUnion₂ U V) r ∈ᴮ markedCircleBorelProbabilityGraph I) : Γ ≤ addCut p q =ᴮ r := by
  obtain ⟨E,hE,he⟩ := markedCircleBorelProbabilityGraph_represents hp
  obtain ⟨F,hF,hf⟩ := markedCircleBorelProbabilityGraph_represents hq
  let W : SectionData I := ⟨E.val ∪ F.val,E.property.union F.property⟩
  have hU : Γ ≤ namedUnion₂ U V ∈ᴮ circleTaggedBorel I 3 :=
    (hr.trans_eq (markedCircleBorelProbabilityGraph_lookup _ r)).trans (inf_le_left.trans inf_le_left)
  have hRep := markedCircleBorelProbabilityGraph_of_section (namedUnion₂ U V) W hU
    (markedCircleBorel_represented_union₂ hE hF)
  have hEq : Γ ≤ namedSectionDataProbability W =ᴮ r :=
    bSet.eq_of_is_func_of_eq (le_top.trans ((markedCircleBorelProbabilityGraph_is_function I).trans
      (inf_le_left.trans inf_le_left))) bSet.bv_refl hRep hr
  exact bSet.bv_trans (addCut_congr he hf)
    (bSet.bv_trans (namedBinarySectionProbability_addCut_union E F (markedCircleBorel_sections_disjoint hd hE hF)) hEq)

private theorem markedCircleBorelProbabilityGraph_countable {I : Type} {Γ : B I} (U : ℕ → Name I) (r : Name I)
    (p : ℕ → Name I)
    (hd : ∀ i j, i ≠ j → Γ ≤ namedDisjointValue (U i) (U j))
    (hp : ∀ n, Γ ≤ bSet.pair (namedChargePrefix U n) (p n) ∈ᴮ markedCircleBorelProbabilityGraph I)
    (hr : Γ ≤ bSet.pair (namedIndexedUnion U) r ∈ᴮ markedCircleBorelProbabilityGraph I) :
    Γ ≤ r =ᴮ countableCutSup p := by
  have hσ : Γ ≤ sigmaFamilyValue (markedCircleInputCarrier I) (circleTaggedBorel I 3) :=
    le_top.trans (generatedBorelName_sigmaFamily _ _)
  have hp₁ (n : ℕ) : Γ ≤ namedChargePrefix U n ∈ᴮ circleTaggedBorel I 3 :=
    ((hp n).trans_eq (markedCircleBorelProbabilityGraph_lookup _ (p n))).trans (inf_le_left.trans inf_le_left)
  have hU (n : ℕ) : Γ ≤ U n ∈ᴮ circleTaggedBorel I 3 :=
    namedEvent_mem_of_disjoint_prefixes U hσ hp₁ hd n
  have hMeas (n : ℕ) : Γ ≤ markedCirclePreimage (U n) ∈ᴮ measuredSectionFamily I :=
    bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (markedCircleBorel_preimage (hU n))
  choose E hE using fun n => measuredSectionFamily_represents (hMeas n)
  have hFunc : Γ ≤ bSet.is_func (markedCircleBorelProbabilityGraph I) :=
    le_top.trans ((markedCircleBorelProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_left))
  have hPref (n : ℕ) : Γ ≤ namedSectionDataProbability (nativeBinarySectionPrefix E n) =ᴮ p n := by
    have hRep := markedCircleBorelProbabilityGraph_of_section (namedChargePrefix U n) (nativeBinarySectionPrefix E n) (hp₁ n)
      (markedCircleBorel_represented_union (fun i : Fin n => U i.val) (fun i => E i.val) (fun i => hE i.val))
    exact bSet.eq_of_is_func_of_eq hFunc bSet.bv_refl hRep (hp n)
  have hUR : Γ ≤ namedIndexedUnion U ∈ᴮ circleTaggedBorel I 3 :=
    (hr.trans_eq (markedCircleBorelProbabilityGraph_lookup _ r)).trans (inf_le_left.trans inf_le_left)
  have hR := markedCircleBorelProbabilityGraph_of_section (namedIndexedUnion U) (nativeBinarySectionUnion E) hUR
    (markedCircleBorel_represented_union U E hE)
  exact bSet.bv_trans (bSet.eq_of_is_func_of_eq hFunc bSet.bv_refl hr hR)
    (bSet.bv_trans (le_top.trans (namedBinarySectionProbability_countablePrefix E)) (countableCutSup_congr_on hPref))

/-- A graph already used by the actual random marked-circle risk forms
a normalized, countably additive internal law on its genuine Borel carrier. -/
theorem markedCircleBorelProbabilityGraph_law (I : Type) :
    NamedProbabilityCutGraph (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I) := by
  have hσ : (⊤ : B I) ≤ sigmaFamilyValue (markedCircleInputCarrier I) (circleTaggedBorel I 3) :=
    generatedBorelName_sigmaFamily _ _
  exact ⟨hσ,markedCircleBorelProbabilityGraph_rounded,sigmaFamilyValue_ambient hσ,
    markedCircleProbabilityGraph_zero I,markedCircleProbabilityGraph_one I,
    fun _ _ => markedCircleBorelProbabilityGraph_bounds inf_le_right,
    fun _ _ _ _ _ _ _ => markedCircleBorelProbabilityGraph_add,
    fun _ U r p _ => markedCircleBorelProbabilityGraph_countable U r p,
    fun _ _ => markedCircleBorelProbabilityGraph_null_iff inf_le_right⟩

theorem markedCircleBorelProbabilityLaw_formula (I : Type) :
    (⊤ : B I) ≤ boolean_realize_bounded_formula (S := V (B I))
      (namedProbabilityLawArguments (markedCircleInputCarrier I) (circleTaggedBorel I 3)
        (markedCircleBorelProbabilityGraph I) (roundedCutCarrier (B I)) (checkedCut 0) (checkedCut 1)
        (markedCircleNullFamily I) (namedProbabilityCutAdditionGraph (B I))) namedProbabilityLawFormula .nil :=
  namedProbabilityCutGraph_iff_canonicalLawFormula.mp (markedCircleBorelProbabilityGraph_law I)

#print axioms markedCircleBorelProbabilityGraph_law
#print axioms markedCircleBorelProbabilityLaw_formula

end A4MarkedCircle

