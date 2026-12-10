import A4NamedCircleLowerGridMarkov
import A4NamedCircleLowerMarkerRisk
import A4CodedNullSigmaIdeal

/-! Replace actual named marker failures by measurable binary events.
The two completed-measure discrepancies are incorporated by null covers. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4CodedNull A4SectionRisk MeasureTheory Set Filter Lattice
open scoped bSet Flypitch ENNReal Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- Failure at the actual marker for a given named training tuple. -/
def markerFailureAtTraining {I : Type} (T : Name I) (n : ℕ) (rule t s : Name I) : B I :=
  let d := markedCircleRiskNames T n
  let mark := tagged 1 (namedCircleParam (fun _ : Sample I => (0 : G)) measurable_const)
  (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s mark)ᶜ

theorem markerFailureAtTraining_ext {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) :
    bSet.B_ext (markerFailureAtTraining T n rule t) := by
  unfold markerFailureAtTraining
  apply bSet.B_ext_neg
  let d := markedCircleRiskNames T n
  let x := tagged 1 (namedCircleParam (fun _ : Sample I => (0 : G)) measurable_const)
  change bSet.B_ext (fun s => successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x)
  unfold successAtValue
  have hKey (s u : Name I) : (s =ᴮ u) ≤ bSet.pair t (bSet.pair s x) =ᴮ bSet.pair t (bSet.pair u x) :=
    bSet.pair_congr bSet.bv_refl (bSet.pair_congr le_rfl bSet.bv_refl)
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf (bSet.B_ext_inf
      (bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (fun h => h.trans (hKey _ _)))
      (bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (fun h => h.trans (hKey _ _))))
      (bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (fun h =>
        bSet.pair_congr (bSet.pair_congr h bSet.bv_refl) bSet.bv_refl))))))

private theorem binaryCoverSection_reads {I : Type} (A : Set (Sample I)) (hA : MeasurableSet A)
    (c : Name I) (hValid : (ofSet A hA : B I) ≤ randomNullCodeValid c) :
    ∃ E : SectionData I,
      (∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val) = 0) ∧
      ∀ F : BinaryReading I, (ofSet ((fun ω => (ω,F.val ω)) ⁻¹' E.val)
         (E.property.preimage (measurable_id.prodMk F.property)) : B I) =
          randomNullCodeCovers c (binaryReadingName F) := by
  obtain ⟨reader,hr,hReads⟩ := exists_reading_of_name c
  let event : Set (Sample I × Stream) := {p | p.2 ∈ binaryCoveredSet (reader p.1)}
  have hE : MeasurableSet event :=
    measurableSet_binaryCoveredSet_joint.preimage ((hr.comp measurable_fst).prodMk measurable_snd)
  refine ⟨⟨event,hE⟩,?_,fun F => ?_⟩
  · have hValue := ofSet_binaryCoverValidValue reader hr hReads
    have he := (ofSet_le_iff _ _).mp (hValid.trans_eq hValue.symm)
    filter_upwards [he] with ω hω hmem
    exact measure_binaryCoveredSet_eq_zero_of_valid (hω hmem)
  · exact ofSet_binaryCoveredValue reader F.val hr F.property hReads (measurableBinaryName_reads F.val F.property)

/-- Actual named grid and admissibility clauses give a jointly measurable
binary event containing marker failure. Its conditional fair mass is at
most eight times the named grid risk bound. -/
theorem markedCircleNamedGrid_marker_failure_event {I : Type}
    (A : Set (Sample I)) (hA : MeasurableSet A) (T rule t : Name I) (n : ℕ) (q : ℚ)
    (hRule : (ofSet A hA : B I) ≤ (markedCircleRiskNames T n).admissible rule)
    (ht : (ofSet A hA : B I) ≤ t ∈ᴮ (markedCircleRiskNames T n).targets)
    (hGrid : ∀ m : ℕ, 0 < m → (ofSet A hA : B I) ≤
      ((markedCircleRiskNames T n).below rule t (bSet.of_nat m) (rationalNameTag q))ᶜ) :
    ∃ E : SectionData I,
      (∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
        fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val) ≤ ENNReal.ofReal (8*(q:ℝ))) ∧
      ∀ F : BinaryReading I,
        (ofSet A hA : B I) ⊓ markerFailureAtTraining T n rule t (namedMarkedCircleIIDReading n F) ≤
          ofSet ((fun ω => (ω,F.val ω)) ⁻¹' E.val)
            (E.property.preimage (measurable_id.prodMk F.property)) := by
  let Γ : B I := ofSet A hA
  let d := markedCircleRiskNames T n
  obtain ⟨score,hs,c,hUnit,hValid,hScore,hCap⟩ :=
    markedCircleAdmissible_namedGrid_lowSuccess_mass A hA T n rule t q hRule ht hGrid
  obtain ⟨N,hN,hLookup⟩ := markedCircleAdmissible_probability_off_exception T n rule t hRule ht
  let pre := binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) N
  have hPre : Γ ≤ randomCodedNull pre :=
    hN.trans ((markedCircleIIDNullFamily_mem n N).le.trans inf_le_right)
  obtain ⟨cN,hValidN,hCoverN⟩ := countable_named_union_cover (fun _ : ℕ => pre) (fun _ => hPre)
  obtain ⟨U,hU,hUNative⟩ := binaryCoverSection_reads A hA c hValid
  obtain ⟨V,hV,hVNative⟩ := binaryCoverSection_reads A hA cN hValidN
  let low : Set (Sample I × Stream) := {z | score z < 7/8}
  have hLow : MeasurableSet low := measurableSet_lt hs measurable_const
  let E : SectionData I := ⟨(U.val ∪ V.val) ∪ low, (U.property.union V.property).union hLow⟩
  refine ⟨E,?_,fun F => ?_⟩
  · filter_upwards [hCap,hU,hV] with ω huv hu hv hω
    have hRaw : fairBinaryRealMeasure (Prod.mk ω ⁻¹' low) ≤ ENNReal.ofReal (8*(q:ℝ)) := by
      have h : fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' low) ≤ 8*(q:ℝ) := by
        have h' := huv hω
        change fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' low) / 8 ≤ (q:ℝ) at h'
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top fairBinaryRealMeasure (Prod.mk ω ⁻¹' low))]
      exact ENNReal.ofReal_le_ofReal h
    change fairBinaryRealMeasure (Prod.mk ω ⁻¹' ((U.val ∪ V.val) ∪ low)) ≤ _
    rw [preimage_union,preimage_union]
    refine (measure_union_le _ _).trans ?_
    have hb := measure_union_le (μ := fairBinaryRealMeasure) (Prod.mk ω ⁻¹' U.val) (Prod.mk ω ⁻¹' V.val)
    rw [hu hω,hv hω,zero_add] at hb
    exact (add_le_add hb hRaw).trans_eq (zero_add _)
  · let z := binaryReadingName F
    let xs := namedMarkedCircleIIDReading n F
    let X := markerFailureAtTraining T n rule t xs
    let Δ := (Γ ⊓ X) ⊓ (randomNullCodeCovers c z)ᶜ ⊓ (randomNullCodeCovers cN z)ᶜ
    have hΓ : Δ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hMiss : Δ ≤ X := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hNoN : Δ ≤ (xs ∈ᴮ N)ᶜ := by
      rw [← imp_bot,← deduction]
      have hP : (z ∈ᴮ pre) = (xs ∈ᴮ N) := markedCircleIIDPreimage_mem_reading n N F
      have hHit := ((le_inf (inf_le_left.trans hΓ) (inf_le_right.trans_eq hP.symm))).trans (hCoverN 0 z)
      exact (le_inf hHit (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le
    have hAvail := (le_inf (le_inf hΓ (le_top.trans (namedMarkedCircleIIDReading_mem n F))) hNoN).trans (hLookup xs)
    let P (p : Name I) := (p ∈ᴮ d.reals) ⊓
      sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t xs d.testing d.testMeasure p
    have hExt : bSet.B_ext P := by
      unfold P
      simp only [sectionProbabilityValue_actualLookup]
      exact bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right
    obtain ⟨p,hp⟩ := bSet.exists_convert hAvail hExt
    have hBound := markedCircleSectionProbability_marker_cap T n rule t xs p (hp.trans inf_le_right) hMiss
    have hVal := (le_inf (le_inf hΓ (inf_le_left.trans inf_le_right)) (hp.trans inf_le_right)).trans (hScore F p)
    have hNumeric := bSet.bv_rw'' hVal hBound bSet.B_ext_subset_left
    let g (ω : Sample I) := score (ω,F.val ω)
    have hg : Measurable g := hs.comp (measurable_id.prodMk F.property)
    have hOutcome : Δ ≤ (ofSet {ω | g ω < 7/8} (measurableSet_lt hg measurable_const) : B I) := by
      rw [measurableRationalCutName_subset_eq] at hNumeric
      exact hNumeric.trans ((ofSet_le_iff _ _).mpr (Eventually.of_forall fun _ hu => lt_of_le_of_lt hu (by norm_num)))
    have hh := _root_.deduction.mp (_root_.deduction.mp hOutcome)
    have hTogether : Γ ⊓ X ≤ (randomNullCodeCovers c z ⊔ randomNullCodeCovers cN z) ⊔
        ofSet {ω | g ω < 7/8} (measurableSet_lt hg measurable_const) := by
      simpa only [_root_.imp,compl_compl,sup_assoc] using hh
    rw [← hUNative F,← hVNative F] at hTogether
    have hLowEq : ((fun ω => (ω,F.val ω)) ⁻¹' low) = {ω | g ω < 7/8} := rfl
    have hUeq : (ofSet ((fun ω => (ω,F.val ω)) ⁻¹' E.val)
        (E.property.preimage (measurable_id.prodMk F.property)) : B I) =
        (ofSet ((fun ω => (ω,F.val ω)) ⁻¹' U.val) (U.property.preimage (measurable_id.prodMk F.property)) ⊔
          ofSet ((fun ω => (ω,F.val ω)) ⁻¹' V.val) (V.property.preimage (measurable_id.prodMk F.property))) ⊔
        ofSet {ω | g ω < 7/8} (measurableSet_lt hg measurable_const) := by
      have he : ((fun ω => (ω,F.val ω)) ⁻¹' E.val) =
          (((fun ω => (ω,F.val ω)) ⁻¹' U.val) ∪ ((fun ω => (ω,F.val ω)) ⁻¹' V.val)) ∪
            {ω | g ω < 7/8} := by
        change ((fun ω => (ω,F.val ω)) ⁻¹' ((U.val ∪ V.val) ∪ low)) = _
        rw [preimage_union,preimage_union,hLowEq]
      exact (ofSet_congr he _ (((U.property.preimage (measurable_id.prodMk F.property)).union
        (V.property.preimage (measurable_id.prodMk F.property))).union
          (measurableSet_lt hg measurable_const))).trans rfl
    exact hTogether.trans_eq hUeq.symm

#print axioms markedCircleNamedGrid_marker_failure_event

end A4MarkedCircle
