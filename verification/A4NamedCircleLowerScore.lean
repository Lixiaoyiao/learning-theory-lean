import A4NamedCircleLowerBandRepresentation

/-! Reconstruct the jointly measurable success score from the actual
completed rational bands, with one uniform named binary null cover. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk A4CodedNull
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev UnitRat := {q : ℚ // 0 ≤ q ∧ q ≤ 1}
private instance : Nonempty UnitRat := ⟨⟨0,by norm_num⟩⟩

private def scoreTerm {I : Type} (E : ℚ → SectionData I) (q : UnitRat) (x : Sample I × Stream) : ℝ :=
  if x ∈ (E q.val).val then 0 else (q.val : ℝ)

private def scoreFromBands {I : Type} (E : ℚ → SectionData I) (x : Sample I × Stream) : ℝ :=
  ⨆ q : UnitRat, scoreTerm E q x

private theorem scoreTerm_bounds {I : Type} (E : ℚ → SectionData I) (q : UnitRat) (x : Sample I × Stream) :
    0 ≤ scoreTerm E q x ∧ scoreTerm E q x ≤ 1 := by
  unfold scoreTerm
  split
  · norm_num
  · exact ⟨by exact_mod_cast q.property.1,by exact_mod_cast q.property.2⟩

private theorem scoreFromBands_measurable {I : Type} (E : ℚ → SectionData I) :
    Measurable (scoreFromBands E) :=
  .iSup fun q => Measurable.ite (E q.val).property measurable_const measurable_const

private theorem scoreFromBands_bounds {I : Type} (E : ℚ → SectionData I) (x : Sample I × Stream) :
    0 ≤ scoreFromBands E x ∧ scoreFromBands E x ≤ 1 := by
  have hB : BddAbove (Set.range fun q : UnitRat => scoreTerm E q x) :=
    ⟨1,forall_mem_range.mpr fun q => (scoreTerm_bounds E q x).2⟩
  exact ⟨((scoreTerm_bounds E ⟨0,by norm_num⟩ x).1.trans (le_ciSup hB _)),
    ciSup_le (fun q => (scoreTerm_bounds E q x).2)⟩

private theorem scoreFromBands_eq_of_comparisons {I : Type} (E : ℚ → SectionData I)
    (x : Sample I × Stream) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (h : ∀ q : ℚ, x ∈ (E q).val ↔ p < (q : ℝ)) : scoreFromBands E x = p := by
  refine le_antisymm (ciSup_le fun q => ?_) ?_
  · unfold scoreTerm
    split
    · exact hp.1
    · exact le_of_not_gt (fun hlt => ‹x ∉ (E q.val).val› ((h q.val).mpr hlt))
  · by_contra! hlt
    obtain ⟨q,hLo,hHi⟩ := exists_rat_btwn hlt
    have hq₀ : 0 ≤ q := by exact_mod_cast (scoreFromBands_bounds E x).1.trans hLo.le
    have hq₁ : q ≤ 1 := by exact_mod_cast hHi.le.trans hp.2
    have hB : BddAbove (Set.range fun q : UnitRat => scoreTerm E q x) :=
      ⟨1,forall_mem_range.mpr fun r => (scoreTerm_bounds E r x).2⟩
    have hq : (q : ℝ) ≤ scoreFromBands E x := by
      have hTerm := le_ciSup hB (⟨q,hq₀,hq₁⟩ : UnitRat)
      simpa only [scoreTerm,if_neg (mt (h q).mp hHi.not_gt)] using hTerm
    exact hLo.not_ge hq

private theorem actualSectionProbability_reading {I : Type} (T : Name I) (n : ℕ) (rule t s p : Name I)
    {Γ : B I}
    (h : let d := markedCircleRiskNames T n
      Γ ≤ sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p) :
    ∃ f : Sample I → ℝ, ∃ hf : Measurable f,
      (Γ ≤ p =ᴮ measurableRationalCutName f hf) ∧ (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) := by
  have hG := h.trans_eq (markedCircleRiskNames_sectionProbability T n rule t s p)
  obtain ⟨E,_,_,_,hReading⟩ := completedBinaryProbabilityGraph_represents
    (hG.trans ((markedCircleCompletedProbabilityGraph_pair _ _).le.trans inf_le_right))
  exact ⟨fun ω => fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val),
    (measurable_measure_prodMk_left E.property).ennreal_toReal,hReading,
    fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩⟩

private theorem sectionBelow_eq_compare {I : Type} (T : Name I) (n : ℕ) (rule t s p : Name I) (q : ℚ)
    {Γ : B I} (hTrain : Γ ≤ s ∈ᴮ (markedCircleRiskNames T n).training)
    (hReal : Γ ≤ p ∈ᴮ dedekindCutSpace I)
    (h : let d := markedCircleRiskNames T n
      Γ ≤ sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p) :
    Γ ⊓ markedCircleSectionBelow T n rule t s q = Γ ⊓ (bSet.pair p (rationalNameTag q) ∈ᴮ realRatLessGraph I) := by
  let d := markedCircleRiskNames T n
  let cap (r : Name I) := bSet.pair r (rationalNameTag q) ∈ᴮ realRatLessGraph I
  let prob (r : Name I) :=
    sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure r
  let cell (r : Name I) := (r ∈ᴮ dedekindCutSpace I) ⊓ (prob r ⊓ cap r)
  change Γ ⊓ ((s ∈ᴮ d.training) ⊓ ⨆ r : Name I, cell r) = Γ ⊓ cap p
  apply le_antisymm
  · apply le_inf inf_le_left
    refine (inf_le_inf_left Γ inf_le_right).trans ?_
    rw [inf_iSup_eq']
    refine iSup_le fun r => ?_
    let Δ := Γ ⊓ cell r
    have hG (a : Name I) := markedCircleRiskNames_sectionProbability T n rule t s a
    have hFunc := (markedCircleCompletedProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_left)
    have hEq : Δ ≤ r =ᴮ p :=
      bSet.eq_of_is_func_of_eq (le_top.trans hFunc) bSet.bv_refl
        ((inf_le_right.trans (inf_le_right.trans inf_le_left)).trans_eq (hG r))
        ((inf_le_left.trans h).trans_eq (hG p))
    exact bSet.mem_congr (bSet.pair_congr hEq bSet.bv_refl) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans inf_le_right))
  · exact le_inf inf_le_left (le_inf (inf_le_left.trans hTrain) (le_iSup_of_le p
      (le_inf (inf_le_left.trans hReal) (le_inf (inf_le_left.trans h) inf_le_right))))

/-- A jointly measurable score on the actual binary IID draw space
recovers every named test success probability off one internally coded
null exception, uniformly over the measurable readings of a draw. -/
theorem markedCircleAdmissible_joint_score {I : Type} (T : Name I) (n : ℕ) (rule t : Name I)
    {Γ : B I} (hRule : Γ ≤ (markedCircleRiskNames T n).admissible rule)
    (ht : Γ ≤ t ∈ᴮ (markedCircleRiskNames T n).targets) :
    let d := markedCircleRiskNames T n
    ∃ s : (Sample I × Stream) → ℝ, ∃ hs : Measurable s, ∃ c : Name I,
      (∀ x, 0 ≤ s x ∧ s x ≤ 1) ∧ (Γ ≤ randomNullCodeValid c) ∧
      ∀ (F : BinaryReading I) (p : Name I),
        let z := binaryReadingName F
        let xs := namedMarkedCircleIIDReading n F
        Γ ⊓ (randomNullCodeCovers c z)ᶜ ⊓
          sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t xs d.testing d.testMeasure p ≤
          p =ᴮ measurableRationalCutName (fun ω => s (ω,F.val ω))
            (hs.comp (measurable_id.prodMk F.property)) := by
  let d := markedCircleRiskNames T n
  choose U a E N _ _ hN hB using fun q : ℚ => markedCircleAdmissible_sublevel_represents T n rule t q hRule ht
  let seq (k : ℕ) := N ((Encodable.decode (α := ℚ) k).getD 0)
  obtain ⟨c,hValid,hCover⟩ := countable_named_union_cover seq (fun k => hN _)
  refine ⟨scoreFromBands E,scoreFromBands_measurable E,c,scoreFromBands_bounds E,hValid,fun F p => ?_⟩
  let z := binaryReadingName F
  let xs := namedMarkedCircleIIDReading n F
  let Δ := Γ ⊓ (randomNullCodeCovers c z)ᶜ ⊓
    sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t xs d.testing d.testMeasure p
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  obtain ⟨f,hf,hRead,hfB⟩ := actualSectionProbability_reading T n rule t xs p (inf_le_right : Δ ≤ _)
  have hR : Δ ≤ p ∈ᴮ dedekindCutSpace I := by
    have h : (⊤ : B I) ≤ measurableRationalCutName f hf ∈ᴮ dedekindCutSpace I := by
      rw [dedekindCutSpace_mem,measurableRationalCut_isDedekind]
    exact bSet.bv_rw' (H := hRead) (h_congr := bSet.B_ext_mem_left) (H_new := le_top.trans h)
  obtain ⟨A,hA,hRep⟩ := Δ.property
  have hΔ : (ofSet A hA : B I) = Δ := Subtype.ext hRep
  have hBand (q : ℚ) : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
      ((ω,F.val ω) ∈ (E q).val ↔ f ω < (q : ℝ)) := by
    have hc : Γ ⊓ (z ∈ᴮ N q) ≤ randomNullCodeCovers c z := by
      simpa only [seq,Encodable.encodek,Option.getD_some] using hCover (Encodable.encode q) z
    have hOutside : Δ ≤ (z ∈ᴮ N q)ᶜ := by
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      exact (le_inf ((le_inf (inf_le_left.trans hΓ) inf_le_right).trans hc)
        (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans inf_compl_eq_bot.le
    have hUnder : Δ ≤ Γ ⊓ (z ∈ᴮ N q)ᶜ := le_inf hΓ hOutside
    let event := (fun ω => (ω,F.val ω)) ⁻¹' (E q).val
    have hEvent : MeasurableSet event := (E q).property.preimage (measurable_id.prodMk F.property)
    have hSet : Δ ⊓ markedCircleSectionBelow T n rule t xs q = Δ ⊓ ofSet event hEvent := by
      calc
        _ = Δ ⊓ ((Γ ⊓ (z ∈ᴮ N q)ᶜ) ⊓ markedCircleSectionBelow T n rule t xs q) := by
          rw [← inf_assoc,inf_eq_left.mpr hUnder]
        _ = Δ ⊓ ((Γ ⊓ (z ∈ᴮ N q)ᶜ) ⊓ ofSet event hEvent) := congrArg (fun w : B I => Δ ⊓ w) (hB q F)
        _ = _ := by rw [← inf_assoc,inf_eq_left.mpr hUnder]
    have hLt := sectionBelow_eq_compare T n rule t xs p q
      (le_top.trans (namedMarkedCircleIIDReading_mem n F)) hR (inf_le_right : Δ ≤ _)
    have hLt' : Δ ⊓ (bSet.pair p (rationalNameTag q) ∈ᴮ realRatLessGraph I) =
        Δ ⊓ (bSet.pair (measurableRationalCutName f hf) (rationalNameTag q) ∈ᴮ realRatLessGraph I) := by
      exact le_antisymm
        (le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr (inf_le_left.trans hRead) bSet.bv_refl)
          bSet.bv_refl inf_le_right))
        (le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr (inf_le_left.trans (bSet.bv_symm hRead)) bSet.bv_refl)
          bSet.bv_refl inf_le_right))
    have hAE := hSet.symm.trans (hLt.trans hLt')
    rw [realRatLessGraph_mem q f hf,← hΔ,← ofSet_inter,← ofSet_inter] at hAE
    filter_upwards [(ofSet_le_iff _ _).mp hAE.le,(ofSet_le_iff _ _).mp hAE.ge] with ω h₁ h₂ hω
    exact ⟨fun h => (h₁ ⟨hω,h⟩).2,fun h => (h₂ ⟨hω,h⟩).2⟩
  change Δ ≤ _
  refine bSet.bv_trans hRead ?_
  rw [← hΔ]
  apply measuredCut_eq_of_ae_on
  filter_upwards [ae_all_iff.mpr hBand] with ω hω hmem
  exact (scoreFromBands_eq_of_comparisons E (ω,F.val ω) (hfB ω) (fun q => hω q hmem)).symm

#print axioms markedCircleAdmissible_joint_score

end A4MarkedCircle
