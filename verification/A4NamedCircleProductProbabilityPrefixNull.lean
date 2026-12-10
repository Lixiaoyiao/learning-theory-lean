import A4NamedCircleProductProbabilityBorel
import A4NamedCircleOperations
import A4NamedSmallCutPrefixes

/-! A translated ordinary draw hits a fixed named initial segment with
probability zero. The result holds on the entire condition where the shift
is a circle point and uses the actual marked-circle probability graph. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers A4Probability
open Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Sample := Coordinates → ℕ → Bool
private abbrev B := RandomRealProbabilityAlgebra Coordinates
private abbrev Name := RandomRationalName Coordinates
private abbrev Index := smallLebesgueCutFamily.type
private abbrev Earlier (j : Index) := {i : Index // smallLebesgueCutRank i ≤ smallLebesgueCutRank j}

private theorem guarded_ext_eq {Γ : B} {x y : Name} {P : Name → B} (h : Γ ≤ x =ᴮ y)
    (hP : bSet.B_ext P) : Γ ⊓ P x = Γ ⊓ P y := by
  exact le_antisymm (le_inf inf_le_left ((inf_le_inf_right _ h).trans (hP x y)))
    (le_inf inf_le_left ((inf_le_inf_right _ (bSet.bv_symm h)).trans (hP y x)))

private def translatedPrefixHitValue (j : Index) (shift x : Name) : B :=
  ⨆ u : Name, (x =ᴮ tagged 2 u) ⊓ (circleAddName u shift ∈ᴮ smallLebesgueCutPrefix j)

private theorem translatedPrefixHitValue_ext (j : Index) (shift : Name) :
    bSet.B_ext (translatedPrefixHitValue j shift) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)

/-- The actual named set of ordinary inputs whose translated label belongs
to the selected inclusive initial segment of the small family. -/
def translatedPrefixHitEvent (j : Index) (shift : Name) : Name :=
  let X := markedCircleInputCarrier Coordinates
  bSet.subset.mk (u := X) (fun i => translatedPrefixHitValue j shift (X.func i))

theorem translatedPrefixHitEvent_mem (j : Index) (shift x : Name) :
    (x ∈ᴮ translatedPrefixHitEvent j shift) = (x ∈ᴮ markedCircleInputCarrier Coordinates) ⊓
      translatedPrefixHitValue j shift x :=
  A4Borel.comprehension_mem_value _ _ (translatedPrefixHitValue_ext j shift) x

private theorem circleParam_eq_of_event (f g : Sample → G) (hf : Measurable f) (hg : Measurable g) :
    (namedCircleParam f hf =ᴮ namedCircleParam g hg) = ofSet {ω | f ω = g ω} (measurableSet_eq_fun hf hg) := by
  apply le_antisymm
  · let v := (namedCircleParam f hf =ᴮ namedCircleParam g hg)
    obtain ⟨A,hA,hRep⟩ := v.property
    have h : (ofSet A hA : B) = v := Subtype.ext hRep
    change v ≤ _
    rw [← h]
    exact (ofSet_le_iff _ _).mpr (namedCircleParam_eq_ae f g hf hg hA h.le)
  · exact namedCircleParam_congr f g hf hg _ (ae_of_all _ (fun _ h => h))

private theorem translatedPrefixHit_mem_reading {Γ : B} (j : Index) (shift : Name)
    (hShift : Γ ≤ shift ∈ᴮ circleParamSpace Coordinates) (g : Sample → Input) (hg : Measurable g) :
    let k := fun ω => (g ω).1.val
    let t := fun ω => (g ω).2
    let hk : Measurable k := (measurable_of_countable Fin.val).comp (measurable_fst.comp hg)
    let ht : Measurable t := measurable_snd.comp hg
    Γ ⊓ (namedMarkedCircleInput g hg ∈ᴮ translatedPrefixHitEvent j shift) = Γ ⊓
      ((tagName k hk =ᴮ bSet.of_nat 2) ⊓
        (circleAddName (namedCircleParam t ht) shift ∈ᴮ smallLebesgueCutPrefix j)) := by
  dsimp only
  let k := fun ω => (g ω).1.val
  let t := fun ω => (g ω).2
  let hk : Measurable k := (measurable_of_countable Fin.val).comp (measurable_fst.comp hg)
  let ht : Measurable t := measurable_snd.comp hg
  let p := namedCircleParam t ht
  let x := namedMarkedCircleInput g hg
  have hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier Coordinates := le_top.trans (namedMarkedCircleInput_mem g hg)
  change Γ ⊓ (x ∈ᴮ translatedPrefixHitEvent j shift) = Γ ⊓
    ((tagName k hk =ᴮ bSet.of_nat 2) ⊓ (circleAddName p shift ∈ᴮ smallLebesgueCutPrefix j))
  rw [translatedPrefixHitEvent_mem,← inf_assoc,inf_eq_left.mpr hx]
  unfold translatedPrefixHitValue
  apply le_antisymm
  · rw [inf_iSup_eq']
    apply iSup_le
    intro u
    let Δ := Γ ⊓ ((x =ᴮ tagged 2 u) ⊓ (circleAddName u shift ∈ᴮ smallLebesgueCutPrefix j))
    have he : Δ ≤ x =ᴮ tagged 2 u := inf_le_right.trans inf_le_left
    have hp : Δ ≤ p =ᴮ u := (bSet.pair_eq_pair_iff.mp he).2
    have hk : Δ ≤ tagName k hk =ᴮ bSet.of_nat 2 := (bSet.pair_eq_pair_iff.mp he).1
    have hAdd : Δ ≤ circleAddName u shift =ᴮ circleAddName p shift :=
      circleAddName_congr_left (bSet.bv_symm hp) (le_top.trans (namedCircleParam_mem t ht)) (inf_le_left.trans hShift)
    exact le_inf inf_le_left (le_inf hk (bSet.mem_congr hAdd bSet.bv_refl (inf_le_right.trans inf_le_right)))
  · apply le_inf inf_le_left
    apply le_iSup_of_le p
    exact le_inf (bSet.pair_congr (inf_le_right.trans inf_le_left) bSet.bv_refl) (inf_le_right.trans inf_le_right)

/-- An arbitrary measurable shift name gives a joint measurable native
representation of the translated-prefix hit. All its sections are Haar-null
in the ordinary part of the marked experiment. -/
theorem exists_translatedPrefixHit_representation {Γ : B} (j : Index) (shift : Name)
    (hShift : Γ ≤ shift ∈ᴮ circleParamSpace Coordinates) :
    ∃ E : Set (Sample × Input), ∃ hE : MeasurableSet E,
      (∀ ω, inputLaw dyadicWeights (Prod.mk ω ⁻¹' E) = 0) ∧
      ∀ (g : Sample → Input) (hg : Measurable g),
        Γ ⊓ (namedMarkedCircleInput g hg ∈ᴮ translatedPrefixHitEvent j shift) = Γ ⊓
          ofSet ((fun ω => (ω,g ω)) ⁻¹' E) (hE.preimage (measurable_id.prodMk hg)) := by
  obtain ⟨s,hs,hShiftEq⟩ := exists_circleParamReading hShift
  haveI : Countable (Earlier j) := smallLebesgueCutPrefixIndex_countable j
  have hParam (i : Earlier j) : (⊤ : B) ≤ smallLebesgueCutFamily.func i.val ∈ᴮ circleParamSpace Coordinates :=
    bSet.mem_of_mem_subset smallLebesgueCutFamily_subset_circleParamSpace
      (bSet.mem_mk' smallLebesgueCutFamily i.val)
  choose q hq hQ using fun i => exists_circleParamReading (hParam i)
  let M : Set (Sample × Input) := {p | p.2.1.val = 2}
  let A (i : Earlier j) : Set (Sample × Input) := {p | p.2.2+s p.1 = q i p.1}
  let E := M ∩ ⋃ i, A i
  have hM : MeasurableSet M := measurableSet_eq_fun
    ((measurable_of_countable Fin.val).comp (measurable_fst.comp measurable_snd)) measurable_const
  have hA (i : Earlier j) : MeasurableSet (A i) := measurableSet_eq_fun
    ((measurable_snd.comp measurable_snd).add (hs.comp measurable_fst)) ((hq i).comp measurable_fst)
  have hE : MeasurableSet E := hM.inter (MeasurableSet.iUnion hA)
  refine ⟨E,hE,fun ω => ?_,fun g hg => ?_⟩
  · let Z (i : Earlier j) : Set Input := {ordinary (q i ω - s ω)}
    have hSub : Prod.mk ω ⁻¹' E ⊆ ⋃ i, Z i := by
      intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz.2
      apply mem_iUnion.mpr
      refine ⟨i,mem_singleton_iff.mpr (Prod.ext ?_ ?_)⟩
      · exact Fin.ext hz.1
      · exact eq_sub_of_add_eq hi
    exact measure_mono_null hSub (measure_iUnion_null (fun i => ordinary_mass_zero dyadicWeights _))
  · let k := fun ω => (g ω).1.val
    let t := fun ω => (g ω).2
    let hk : Measurable k := (measurable_of_countable Fin.val).comp (measurable_fst.comp hg)
    let ht : Measurable t := measurable_snd.comp hg
    let add := fun ω => t ω+s ω
    have hadd : Measurable add := ht.add hs
    let p := namedCircleParam t ht
    let Btag := (tagName k hk =ᴮ bSet.of_nat 2)
    have hAdd : Γ ≤ circleAddName p shift =ᴮ namedCircleParam add hadd :=
      circleAddName_exact p shift t s ht hs bSet.bv_refl hShiftEq
    let C (i : Earlier j) : Set Sample := {ω | add ω = q i ω}
    have hC (i : Earlier j) : MeasurableSet (C i) := measurableSet_eq_fun hadd (hq i)
    have hOne (i : Earlier j) : (namedCircleParam add hadd =ᴮ smallLebesgueCutFamily.func i.val) = ofSet (C i) (hC i) := by
      have he1 := guarded_ext_eq (hQ i) (bSet.B_ext_bv_eq_right (x := namedCircleParam add hadd))
      have he2 := circleParam_eq_of_event add (q i) hadd (hq i)
      simpa only [top_inf_eq] using he1.trans ((congrArg (fun x : B => ⊤ ⊓ x) he2))
    have hPref : (namedCircleParam add hadd ∈ᴮ smallLebesgueCutPrefix j) =
        (ofSet (⋃ i, C i) (MeasurableSet.iUnion hC) : B) := by
      rw [smallLebesgueCutPrefix_mem_value,ofSet_iUnion C hC]
      exact iSup_congr hOne
    have hKey : Btag = (ofSet {ω | k ω = 2} (hk (measurableSet_singleton 2)) : B) := tagName_eq_checked_nat k hk 2
    calc
      _ = Γ ⊓ (Btag ⊓ (circleAddName p shift ∈ᴮ smallLebesgueCutPrefix j)) :=
        translatedPrefixHit_mem_reading j shift hShift g hg
      _ = Btag ⊓ (Γ ⊓ (circleAddName p shift ∈ᴮ smallLebesgueCutPrefix j)) := by ac_rfl
      _ = Btag ⊓ (Γ ⊓ (namedCircleParam add hadd ∈ᴮ smallLebesgueCutPrefix j)) :=
        congrArg (fun x => Btag ⊓ x) (guarded_ext_eq hAdd bSet.B_ext_mem_left)
      _ = Γ ⊓ (Btag ⊓ (namedCircleParam add hadd ∈ᴮ smallLebesgueCutPrefix j)) := by ac_rfl
      _ = _ := by
        rw [hKey,hPref]
        have hT : MeasurableSet {ω : Sample | k ω = 2} := hk (measurableSet_singleton 2)
        rw [← ofSet_inter hT (MeasurableSet.iUnion hC)]
        refine congrArg (fun x => Γ ⊓ x) (ofSet_congr ?_ _ _)
        ext ω
        simp only [k,C,add,t,E,M,A,mem_inter_iff,mem_setOf_eq,mem_preimage,mem_iUnion]

/-- In the actual pushed-forward marginal probability graph a translated
ordinary hit of any fixed countable named prefix has probability zero. -/
theorem translatedPrefixHitEvent_probability_zero {Γ : B} (j : Index) (shift : Name)
    (hShift : Γ ≤ shift ∈ᴮ circleParamSpace Coordinates) :
    Γ ≤ bSet.pair (translatedPrefixHitEvent j shift)
      (measurableRationalCutName (fun _ : Sample => (0 : ℝ)) measurable_const) ∈ᴮ
        markedCircleCompletedProbabilityGraph Coordinates := by
  obtain ⟨E,hE,hNull,hRead⟩ := exists_translatedPrefixHit_representation j shift hShift
  let S := translatedPrefixHitEvent j shift
  have hSub : Γ ≤ S ⊆ᴮ markedCircleInputCarrier Coordinates := bSet.subset.mk_subset
  have hValue := binaryPushforwardProbabilityGraph_of_native_section (markedCircleInputCarrier Coordinates)
    (markedCircleDecodeGraph Coordinates) S (inputLaw dyadicWeights) fairMarkedCircle
    fairMarkedCircle_measurePreserving E hE hSub (fun f hf => by
      let F : StreamReading Coordinates := ⟨f,hf⟩
      rw [show (measurableBinaryName f hf ∈ᴮ binaryDecoderPreimage (markedCircleDecodeGraph Coordinates) S) =
        (namedMarkedCircleInput (fairMarkedCircle ∘ f) (fairMarkedCircle_measurePreserving.measurable.comp hf) ∈ᴮ S)
        from markedCirclePreimage_mem_reading S F]
      exact hRead _ _)
  have hZero : (fun ω : Sample => (inputLaw dyadicWeights).real (Prod.mk ω ⁻¹' E)) = fun _ => (0 : ℝ) := by
    funext ω
    simp only [measureReal_def,hNull,ENNReal.toReal_zero]
  have hCut : measurableRationalCutName (fun ω : Sample => (inputLaw dyadicWeights).real (Prod.mk ω ⁻¹' E))
      (measurable_measure_prodMk_left hE).ennreal_toReal = measurableRationalCutName
        (fun _ : Sample => (0 : ℝ)) measurable_const := by
    congr 1
  exact hValue.trans_eq (congrArg (fun p => bSet.pair S p ∈ᴮ markedCircleCompletedProbabilityGraph Coordinates) hCut)

#print axioms exists_translatedPrefixHit_representation
#print axioms translatedPrefixHitEvent_probability_zero

end A4MarkedCircle
