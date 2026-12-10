import A4NamedCircleLowerSummableRules

/-! Localized sample counts in the random-model lower bound. -/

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

/-- The normalized Haar mass cap obtained by the two Markov estimates. -/
def namedCircleFailureCost (n : ℕ) (q : ℚ) : ℝ≥0∞ :=
  (ENNReal.ofReal (8*(q:ℝ)) / (((n+1 : ℕ) : ℝ≥0∞) * singleCircleWeight dyadicWeights n)) / (1/2)

private theorem partitionedConditionalMean_fresh (A : Set Sample) (hA : MeasurableSet A)
    (part : ℕ → ℕ → Set Sample) (hPart : ∀ k n, MeasurableSet (part k n))
    (hDisj : ∀ k, Pairwise (fun a b => Disjoint (part k a) (part k b)))
    (q : ℕ → ℕ → ℚ) (E : ℕ → ℕ → SectionData Coordinates)
    (hCap : ∀ k n, ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ part k n →
      fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E k n).val) ≤ ENNReal.ofReal (8*(q k n:ℝ)))
    (cost : ℕ → ℝ≥0∞) (hCost : ∀ k n, namedCircleFailureCost n (q k n) ≤ cost k)
    (hSum : (∑' k, cost k) ≠ ∞)
    (shift : Sample × G → G) (hShift : Measurable shift)
    (hPres : ∀ ω, MeasurePreserving (fun x => shift (ω,x)) haar haar) :
    ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A → ∀ᶠ k : ℕ in atTop,
        ∀ n, ω ∈ part k n →
          conditionalFailureMean n (E k n).val (ω,shift (ω,coordinateHaar j ω)) < 1/2 := by
  let bad (k n : ℕ) : Set (Sample × G) :=
    {z | (1/2 : ℝ≥0∞) ≤ conditionalFailureMean n (E k n).val (z.1,shift z)}
  let D (k : ℕ) : Set (Sample × G) := ⋃ n, (Prod.fst ⁻¹' part k n) ∩ bad k n
  have hD (k : ℕ) : MeasurableSet (D k) := MeasurableSet.iUnion fun n =>
    ((hPart k n).preimage measurable_fst).inter (measurableSet_le measurable_const
      ((conditionalFailureMean_measurable n (E k n).val (E k n).property).comp
        (measurable_fst.prodMk hShift)))
  have hTotal : ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A →
      (∑' k, haar (Prod.mk ω ⁻¹' D k)) ≠ ∞ := by
    filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (hCap k))] with ω hω _
    have hLocal (k : ℕ) : haar (Prod.mk ω ⁻¹' D k) ≤ cost k := by
      by_cases hh : ∃ n, ω ∈ part k n
      · obtain ⟨n,hn⟩ := hh
        have hFiber : Prod.mk ω ⁻¹' D k = Prod.mk ω ⁻¹' bad k n := by
          ext x
          simp only [D,mem_preimage,mem_iUnion,mem_inter_iff]
          constructor
          · rintro ⟨m,hm,hb⟩
            have he : m = n := by
              by_contra hne
              exact (Set.disjoint_left.mp (hDisj k hne)) hm hn
            simpa only [he] using hb
          · exact fun hb => ⟨n,hn,hb⟩
        rw [hFiber]
        exact (conditionalFailureMean_bad_mass_le n (E k n).val (E k n).property ω
          (fun x => shift (ω,x)) (hPres ω) _ (hω k n hn)).trans (hCost k n)
      · have hFiber : Prod.mk ω ⁻¹' D k = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨n,hn,_⟩ := mem_iUnion.mp hx
          exact hh ⟨n,hn⟩
        rw [hFiber,measure_empty]
        exact zero_le _
    exact ((ENNReal.tsum_le_tsum hLocal).trans_lt (lt_top_iff_ne_top.mpr hSum)).ne
  obtain ⟨S,hS,hFresh⟩ := freshHaar_eventually_ae A hA D hD hTotal
  refine ⟨S,hS,fun j hj => ?_⟩
  filter_upwards [hFresh j hj] with ω hω ha
  exact (hω ha).mono (fun k hk n hn => lt_of_not_ge (fun hb => hk (mem_iUnion.mpr ⟨n,hn,hb⟩)))

/-- The random model rules out summable normalized named risks even when
the sample count is chosen separately on countably many forcing conditions. -/
theorem randomModel_markedCircle_no_partitioned_summable_named_risks
    (A : Set Sample) (hA : MeasurableSet A) (part : ℕ → ℕ → Set Sample)
    (hPart : ∀ k n, MeasurableSet (part k n)) (hSub : ∀ k n, part k n ⊆ A)
    (hCover : ∀ k, ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A → ∃ n, ω ∈ part k n)
    (hDisj : ∀ k, Pairwise (fun a b => Disjoint (part k a) (part k b)))
    (q : ℕ → ℕ → ℚ) (rule : ℕ → ℕ → Name)
    (hRule : ∀ k n, (ofSet (part k n) (hPart k n) : B) ≤ (markedCircleRiskNames T (n+1)).admissible (rule k n))
    (hGrid : ∀ k n (t : Name) m, 0 < m →
      (ofSet (part k n) (hPart k n) : B) ⊓ (t ∈ᴮ (markedCircleRiskNames T (n+1)).targets) ≤
        ((markedCircleRiskNames T (n+1)).below (rule k n) t (bSet.of_nat m) (rationalNameTag (q k n)))ᶜ)
    (cost : ℕ → ℝ≥0∞) (hCost : ∀ k n, namedCircleFailureCost n (q k n) ≤ cost k)
    (hSum : (∑' k, cost k) ≠ ∞) :
    (ofSet A hA : B) ≤ ⊥ := by
  let Γ : B := ofSet A hA
  let cond (k n : ℕ) : B := ofSet (part k n) (hPart k n)
  have hWeaken (k n : ℕ) : cond k n ≤ Γ := (ofSet_le_iff _ _).mpr (Eventually.of_forall (hSub k n))
  have hRisk (k n : ℕ) (t : Name) (ht : cond k n ≤ t ∈ᴮ (markedCircleRiskNames T (n+1)).targets) :
      ∃ E : SectionData Coordinates,
        (∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ part k n →
          fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val) ≤ ENNReal.ofReal (8*(q k n:ℝ))) ∧
        ∀ R : BinaryReading Coordinates,
          cond k n ⊓ markerFailureAtTraining T (n+1) (rule k n) t (namedMarkedCircleIIDReading (n+1) R) ≤
            ofSet ((fun ω => (ω,R.val ω)) ⁻¹' E.val)
              (E.property.preimage (measurable_id.prodMk R.property)) :=
    markedCircleNamedGrid_marker_failure_event (part k n) (hPart k n) T (rule k n) t (n+1) (q k n) (hRule k n) ht
      (fun m hm => (le_inf le_rfl ht).trans (hGrid k n t m hm))
  have hRead (i : T.type) :
      ∃ f : Sample → G, ∃ hf : Measurable f, (Γ ≤ T.func i =ᴮ namedCircleParam f hf) ∧
        (Γ ≤ namedCircleParam f hf ∈ᴮ T) := by
    have hm : Γ ≤ T.func i ∈ᴮ T := bSet.mem_mk'' (x := T) (a := i) le_top
    have hC := bSet.mem_of_mem_subset (le_top.trans smallLebesgueCutFamily_subset_circleParamSpace) hm
    obtain ⟨f,hf,he⟩ := exists_circleParamReading hC
    exact ⟨f,hf,he,bSet.mem_congr he bSet.bv_refl hm⟩
  choose f hf hName hSmall using hRead
  let target (i : T.type) := tagged 0 (namedCircleParam (f i) (hf i))
  have hTarget (i : T.type) (k n : ℕ) : cond k n ≤ target i ∈ᴮ (markedCircleRiskNames T (n+1)).targets :=
    constantTarget_mem T _ ((hWeaken k n).trans (hSmall i))
  choose E hCap hEvt using fun (i : T.type) k n => hRisk k n (target i) (hTarget i k n)
  have hRows (i : T.type) : ∃ S : Set Coordinates, S.Countable ∧ ∀ j ∉ S,
      ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∈ A → ∀ᶠ k : ℕ in atTop,
        ∀ n, ω ∈ part k n → conditionalFailureMean n (E i k n).val (ω,f i ω-coordinateHaar j ω) < 1/2 :=
    partitionedConditionalMean_fresh A hA part hPart hDisj q (E i) (hCap i) cost hCost hSum
      (fun z => f i z.1-z.2) (((hf i).comp measurable_fst).sub measurable_snd)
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
  have hTranslate (k n : ℕ) : cond k n ≤ translate ∈ᴮ (markedCircleRiskNames T (n+1)).targets :=
    translationTarget_mem T _ (le_top.trans (namedCircleParam_mem g hg))
  choose F hColCap hColEvt using fun k n => hRisk k n translate (hTranslate k n)
  obtain ⟨U,hU,hCols⟩ := partitionedConditionalMean_fresh A hA part hPart hDisj q F hColCap cost hCost hSum
    (fun z => z.2-g z.1) (measurable_snd.sub (hg.comp measurable_fst)) (fun ω => measurePreserving_sub_right haar (g ω))
  obtain ⟨i,l,hl,he⟩ := smallLebesgueCutFamily_has_fresh_entry U hU
  have hSameName : Γ ≤ namedCircleParam (f i) (hf i) =ᴮ namedCircleParam (coordinateHaar l) (coordinateHaar_measurable l) := by
    have h : Γ ≤ T.func i =ᴮ namedCircleParam (coordinateHaar l) (coordinateHaar_measurable l) := by
      rw [he]
      exact le_top.trans (bSet.bv_symm (namedCircleParam_coordinate l))
    exact bSet.bv_trans (bSet.bv_symm (hName i)) h
  have hSame := namedCircleParam_eq_ae (f i) (coordinateHaar l) (hf i) (coordinateHaar_measurable l) hA hSameName
  have hPair (k n : ℕ) := namedCircleAmbiguous_conditionalFailureMean_pair
    (part k n) (hPart k n) T (rule k n) n (f i) g (hf i) hg (E i k n) (F k n)
    smallLebesgueCutFamily_subset_circleParamSpace ((hWeaken k n).trans (hSmall i))
    ((hRule k n).trans (inf_le_left.trans inf_le_left)) (hEvt i k n) (hColEvt k n)
  have hImpossible : ∀ᵐ ω ∂randomRealProductMeasure Coordinates, ω ∉ A := by
    filter_upwards [hRows i j (hj i),hCols l hl,hSame,ae_all_iff.mpr (fun k => ae_all_iff.mpr (hPair k)),ae_all_iff.mpr hCover]
      with ω hr hc he hp hC ha
    obtain ⟨k,hk,hk'⟩ := ((hr ha).and (hc ha)).exists
    obtain ⟨n,hn⟩ := hC k ha
    have hk := hk n hn
    have hk' := hk' n hn
    have hjoint := hp k n hn
    change conditionalFailureMean n (E i k n).val (ω,f i ω-g ω) < 1/2 at hk
    change conditionalFailureMean n (F k n).val (ω,coordinateHaar l ω-g ω) < 1/2 at hk'
    rw [← he ha] at hk'
    have hBoth := ENNReal.add_lt_add hk hk'
    rw [ENNReal.add_halves] at hBoth
    exact hBoth.not_ge hjoint
  have hA0 : randomRealProductMeasure Coordinates A = 0 := by
    simpa only [ae_iff,not_not] using hImpossible
  exact ((ofSet_eq_bot_iff hA).mpr hA0).le

#print axioms randomModel_markedCircle_no_partitioned_summable_named_risks

end A4MarkedCircle
