import A4NamedCircleLowerPairedMajorants
import A4NamedHaarBorelCantelli
import A4DedekindCoverCardinals

/-! In the actual random-real model there is no summable sequence of
normalized named risk bounds on the marked-circle family. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk MeasureTheory Set Filter Lattice
open scoped bSet Flypitch ENNReal Cardinal Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Coordinates : Type := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Sample : Type := Coordinates → ℕ → Bool
private abbrev B := RandomRealProbabilityAlgebra Coordinates
private abbrev Name := bSet B
private abbrev T := smallLebesgueCutFamily

private def coordinateHaar (j : Coordinates) (ω : Sample) : G := fairHaarParameter (ω j)

private theorem coordinateHaar_measurable (j : Coordinates) : Measurable (coordinateHaar j) :=
  fairHaarParameter_measurePreserving.measurable.comp (measurable_pi_apply j)

theorem freshHaar_eventually_ae (A : Set Sample) (hA : MeasurableSet A)
    (E : ℕ → Set (Sample × G)) (hE : ∀ k, MeasurableSet (E k))
    (hSum : ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A → (∑' k, haar (Prod.mk ω ⁻¹' E k)) ≠ ∞) :
    ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A → ∀ᶠ k : ℕ in atTop, (ω,coordinateHaar j ω) ∉ E k := by
  let F (k : ℕ) := decoderSectionData fairHaarParameter fairHaarParameter_measurePreserving.measurable (E k) (hE k)
  let L := binaryLimsupSection F
  obtain ⟨S,hS,hFresh⟩ := namedHaarLimsupSection_fresh E hE A hA hSum
  refine ⟨S,hS,fun j hj => ?_⟩
  have h := hFresh j hj
  have hjm : Measurable (fun ω : Sample => ω j) := measurable_pi_apply j
  change (ofSet A hA : B) ⊓ (randomRealName j ∈ᴮ namedBinarySection L.val L.property) = ⊥ at h
  rw [show randomRealName j = measurableBinaryName (fun ω : Sample => ω j) hjm from rfl,
    namedBinarySection_mem_measuredPoint,← ofSet_inter] at h
  have hNull := (ofSet_eq_bot_iff _).mp h
  have hNo : ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A → (ω,ω j) ∉ L.val := by
    apply ae_iff.mpr
    convert hNull using 2
    ext ω
    simp only [mem_setOf_eq,mem_inter_iff,mem_preimage]
    tauto
  filter_upwards [hNo] with ω hω ha
  have hz : ω j ∉ Prod.mk ω ⁻¹' L.val := hω ha
  rw [binaryLimsupSection_fibre,mem_limsup_iff_frequently_mem] at hz
  exact not_not.mp hz

private def rowCost (n : ℕ) (q : ℚ) : ℝ≥0∞ :=
  (ENNReal.ofReal (8*(q:ℝ)) / (((n+1 : ℕ) : ℝ≥0∞) * singleCircleWeight dyadicWeights n)) / (1/2)

private theorem conditionalMean_fresh (A : Set Sample) (hA : MeasurableSet A)
    (n : ℕ → ℕ) (q : ℕ → ℚ) (E : ℕ → SectionData Coordinates)
    (hCap : ∀ k, ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A →
      fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E k).val) ≤ ENNReal.ofReal (8*(q k:ℝ)))
    (hSum : (∑' k, rowCost (n k) (q k)) ≠ ∞)
    (shift : Sample × G → G) (hShift : Measurable shift)
    (hPres : ∀ ω, MeasurePreserving (fun x => shift (ω,x)) haar haar) :
    ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A → ∀ᶠ k : ℕ in atTop,
        conditionalFailureMean (n k) (E k).val (ω,shift (ω,coordinateHaar j ω)) < 1/2 := by
  let D (k : ℕ) : Set (Sample × G) := {z | (1/2 : ℝ≥0∞) ≤ conditionalFailureMean (n k) (E k).val (z.1,shift z)}
  have hD (k : ℕ) : MeasurableSet (D k) := measurableSet_le measurable_const
    ((conditionalFailureMean_measurable (n k) (E k).val (E k).property).comp
      (measurable_fst.prodMk hShift))
  have hTotal : ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A →
      (∑' k, haar (Prod.mk ω ⁻¹' D k)) ≠ ∞ := by
    filter_upwards [ae_all_iff.mpr hCap] with ω hω ha
    have hB (k : ℕ) : haar (Prod.mk ω ⁻¹' D k) ≤ rowCost (n k) (q k) :=
      conditionalFailureMean_bad_mass_le (n k) (E k).val (E k).property ω
        (fun x => shift (ω,x)) (hPres ω) _ (hω k ha)
    exact ((ENNReal.tsum_le_tsum hB).trans_lt (lt_top_iff_ne_top.mpr hSum)).ne
  obtain ⟨S,hS,hFresh⟩ := freshHaar_eventually_ae A hA D hD hTotal
  refine ⟨S,hS,fun j hj => ?_⟩
  filter_upwards [hFresh j hj] with ω hω ha
  exact (hω ha).mono (fun _ h => lt_of_not_ge h)

/-- The actual random model rules out any sequence of admissible named
rules with summable uniform grid risk caps normalized by the probability
of one ordinary observation. Sample counts can vary with the sequence. -/
theorem randomModel_markedCircle_no_summable_named_risks (A : Set Sample) (hA : MeasurableSet A)
    (n : ℕ → ℕ) (q : ℕ → ℚ) (rule : ℕ → Name)
    (hRule : ∀ k, (ofSet A hA : B) ≤ (markedCircleRiskNames T (n k+1)).admissible (rule k))
    (hGrid : ∀ k (t : Name) m, 0 < m →
      (ofSet A hA : B) ⊓ (t ∈ᴮ (markedCircleRiskNames T (n k+1)).targets) ≤
        ((markedCircleRiskNames T (n k+1)).below (rule k) t (bSet.of_nat m) (rationalNameTag (q k)))ᶜ)
    (hSum : (∑' k, rowCost (n k) (q k)) ≠ ∞) :
    (ofSet A hA : B) ≤ ⊥ := by
  let Γ : B := ofSet A hA
  have hRisk (k : ℕ) (t : Name) (ht : Γ ≤ t ∈ᴮ (markedCircleRiskNames T (n k+1)).targets) :
      ∃ E : SectionData Coordinates,
        (∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A →
          fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val) ≤ ENNReal.ofReal (8*(q k:ℝ))) ∧
        ∀ R : BinaryReading Coordinates,
          Γ ⊓ markerFailureAtTraining T (n k+1) (rule k) t (namedMarkedCircleIIDReading (n k+1) R) ≤
            ofSet ((fun ω => (ω,R.val ω)) ⁻¹' E.val)
              (E.property.preimage (measurable_id.prodMk R.property)) :=
    markedCircleNamedGrid_marker_failure_event A hA T (rule k) t (n k+1) (q k) (hRule k) ht
      (fun m hm => (le_inf le_rfl ht).trans (hGrid k t m hm))
  have hRead (i : T.type) :
      ∃ f : Sample → G, ∃ hf : Measurable f, (Γ ≤ T.func i =ᴮ namedCircleParam f hf) ∧
        (Γ ≤ namedCircleParam f hf ∈ᴮ T) := by
    have hm : Γ ≤ T.func i ∈ᴮ T := bSet.mem_mk'' (x := T) (a := i) le_top
    have hC := bSet.mem_of_mem_subset (le_top.trans smallLebesgueCutFamily_subset_circleParamSpace) hm
    obtain ⟨f,hf,he⟩ := exists_circleParamReading hC
    exact ⟨f,hf,he,bSet.mem_congr he bSet.bv_refl hm⟩
  choose f hf hName hSmall using hRead
  let target (i : T.type) := tagged 0 (namedCircleParam (f i) (hf i))
  have hTarget (i : T.type) (k : ℕ) : Γ ≤ target i ∈ᴮ (markedCircleRiskNames T (n k+1)).targets :=
    constantTarget_mem T _ (hSmall i)
  choose E hCap hEvt using fun (i : T.type) k => hRisk k (target i) (hTarget i k)
  have hRows (i : T.type) : ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A → ∀ᶠ k : ℕ in atTop,
        conditionalFailureMean (n k) (E i k).val (ω,f i ω-coordinateHaar j ω) < 1/2 :=
    conditionalMean_fresh A hA n q (E i) (hCap i) hSum (fun z => f i z.1-z.2)
      (((hf i).comp measurable_fst).sub measurable_snd)
      (fun ω => Measure.measurePreserving_sub_left haar (f i ω))
  choose S hS hRows using hRows
  have h1 : #T.type = Cardinal.aleph 1 := by
    change #((bSet.check (PSet.card_ex (Cardinal.aleph 1)) : Name).type) = _
    rw [bSet.check_type']
    exact PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)
  have h2 : #Coordinates = Cardinal.aleph 2 := PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 2)
  have hlt : #T.type < #Coordinates := by rw [h1,h2]; exact PSet.aleph_one_lt_aleph_two
  have hu : (ℵ₀ : Cardinal) < #Coordinates := by
    rw [h2]
    exact Cardinal.aleph0_lt_aleph_one.trans PSet.aleph_one_lt_aleph_two
  obtain ⟨j,hj⟩ := countable_supports_have_fresh hlt hu S hS
  let g := coordinateHaar j
  let hg := coordinateHaar_measurable j
  let translate := tagged 1 (namedCircleParam g hg)
  have hTranslate (k : ℕ) : Γ ≤ translate ∈ᴮ (markedCircleRiskNames T (n k+1)).targets :=
    translationTarget_mem T _ (le_top.trans (namedCircleParam_mem g hg))
  choose F hColCap hColEvt using fun k => hRisk k translate (hTranslate k)
  obtain ⟨U,hU,hCols⟩ := conditionalMean_fresh A hA n q F hColCap hSum (fun z => z.2-g z.1)
    (measurable_snd.sub (hg.comp measurable_fst)) (fun ω => measurePreserving_sub_right haar (g ω))
  obtain ⟨i,l,hl,he⟩ := smallLebesgueCutFamily_has_fresh_entry U hU
  have hSameName : Γ ≤ namedCircleParam (f i) (hf i) =ᴮ namedCircleParam (coordinateHaar l) (coordinateHaar_measurable l) := by
    have h : Γ ≤ T.func i =ᴮ namedCircleParam (coordinateHaar l) (coordinateHaar_measurable l) := by
      rw [he]
      exact le_top.trans (bSet.bv_symm (namedCircleParam_coordinate l))
    exact bSet.bv_trans (bSet.bv_symm (hName i)) h
  have hSame := namedCircleParam_eq_ae (f i) (coordinateHaar l) (hf i) (coordinateHaar_measurable l) hA hSameName
  have hPair (k : ℕ) := namedCircleAmbiguous_conditionalFailureMean_pair A hA T (rule k) (n k)
    (f i) g (hf i) hg (E i k) (F k) smallLebesgueCutFamily_subset_circleParamSpace (hSmall i)
    ((hRule k).trans (inf_le_left.trans inf_le_left)) (hEvt i k) (hColEvt k)
  have hImpossible : ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∉ A := by
    filter_upwards [hRows i j (hj i),hCols l hl,hSame,ae_all_iff.mpr hPair] with ω hr hc he hp ha
    obtain ⟨k,hk,hk'⟩ := ((hr ha).and (hc ha)).exists
    have hjoint := hp k ha
    change conditionalFailureMean (n k) (E i k).val (ω,f i ω-g ω) < 1/2 at hk
    change conditionalFailureMean (n k) (F k).val (ω,coordinateHaar l ω-g ω) < 1/2 at hk'
    rw [← he ha] at hk'
    have hBoth := ENNReal.add_lt_add hk hk'
    rw [ENNReal.add_halves] at hBoth
    exact hBoth.not_ge hjoint
  have hA0 : randomRealProductMeasure Coordinates A = 0 := by
    simpa only [ae_iff,not_not] using hImpossible
  exact ((ofSet_eq_bot_iff hA).mpr hA0).le

#print axioms randomModel_markedCircle_no_summable_named_risks

end A4MarkedCircle
