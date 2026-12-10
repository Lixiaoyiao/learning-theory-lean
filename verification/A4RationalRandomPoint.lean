import A4CheckedRationals
import LeanPapers.DirectSums.Risk.FairBinaryLebesgueTransport
import LeanPapers.DirectSums.Risk.MeasureBooleanOperations

/-! Rational lower cuts named by measurable real-valued functions. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Filter
open scoped bSet Flypitch Classical ENNReal

noncomputable section

private abbrev Sample (I : Type) := I → ℕ → Bool

private def cutEvent {I : Type} (f : Sample I → ℝ) (q : ℚ) : Set (Sample I) :=
  {ω | (q : ℝ) < f ω}

private theorem measurableSet_cutEvent {I : Type} {f : Sample I → ℝ} (hf : Measurable f) (q : ℚ) :
    MeasurableSet (cutEvent f q) := measurableSet_lt measurable_const hf

private def cutBit {I : Type} (f : Sample I → ℝ) (hf : Measurable f) (q : ℚ) : RandomRealProbabilityAlgebra I :=
  ofSet (cutEvent f q) (measurableSet_cutEvent hf q)

/-- The actual Boolean name of the strict rational lower cut of a measurable
real-valued function on the random forcing sample space. -/
def measurableRationalCutName {I : Type} (f : Sample I → ℝ) (hf : Measurable f) : RandomRationalName I :=
  bSet.set_of_indicator (u := rationalNameCarrier I) (fun q => cutBit f hf q)

theorem measurableRationalCutName_subset {I : Type} (f : Sample I → ℝ) (hf : Measurable f) :
    (⊤ : RandomRealProbabilityAlgebra I) ≤ measurableRationalCutName f hf ⊆ᴮ rationalNameCarrier I :=
  bSet.check_set_of_indicator_subset

/-- Membership of a checked rational in the name is exactly its comparison event. -/
theorem measurableRationalCutName_mem_tag {I : Type} (f : Sample I → ℝ) (hf : Measurable f) (q : ℚ) :
    (rationalNameTag q ∈ᴮ measurableRationalCutName f hf) =
      ofSet (cutEvent f q) (measurableSet_cutEvent hf q) := by
  rw [bSet.mem_unfold]
  change (⨆ p : ℚ, cutBit f hf p ⊓ (rationalNameTag q =ᴮ rationalNameTag p)) = cutBit f hf q
  apply le_antisymm
  · apply iSup_le
    intro p
    by_cases h : q = p
    · rw [h]
      exact inf_le_left
    · rw [rationalNameTag_neq h,inf_bot_eq]
      exact bot_le
  · exact le_iSup_of_le q (le_inf le_rfl bSet.bv_refl)

/-- The five Boolean-valued conditions for a nonempty proper rounded lower cut
of the checked ordered rational carrier. -/
def rationalDedekindCutValue {I : Type} (C : RandomRationalName I) : RandomRealProbabilityAlgebra I :=
  (C ⊆ᴮ rationalNameCarrier I) ⊓
  (⨆ q : RandomRationalName I, (q ∈ᴮ rationalNameCarrier I) ⊓ (q ∈ᴮ C)) ⊓
  (⨆ q : RandomRationalName I, (q ∈ᴮ rationalNameCarrier I) ⊓ (q ∈ᴮ C)ᶜ) ⊓
  (⨅ p : RandomRationalName I, (p ∈ᴮ rationalNameCarrier I) ⟹
    ⨅ q : RandomRationalName I, (q ∈ᴮ rationalNameCarrier I) ⟹
      ((rationalNameLess p q ⊓ (q ∈ᴮ C)) ⟹ (p ∈ᴮ C))) ⊓
  (⨅ p : RandomRationalName I, (p ∈ᴮ rationalNameCarrier I) ⟹ ((p ∈ᴮ C) ⟹
    ⨆ q : RandomRationalName I, (q ∈ᴮ rationalNameCarrier I) ⊓
      (rationalNameLess p q ⊓ (q ∈ᴮ C))))

private theorem ofSet_iSup_eq_top {I : Type} {K : Type*} [Countable K]
    (A : K → Set (Sample I)) (hA : ∀ k, MeasurableSet (A k))
    (he : (⋃ k, A k) = univ) :
    (⨆ k, (ofSet (A k) (hA k) : RandomRealProbabilityAlgebra I)) = ⊤ := by
  rw [← ofSet_iUnion A hA]
  exact (ofSet_congr he _ MeasurableSet.univ).trans ofSet_univ

/-- Measurable real functions give genuine rounded lower cuts in the
Boolean model of the checked rational order. -/
theorem measurableRationalCut_isDedekind {I : Type} (f : Sample I → ℝ) (hf : Measurable f) :
    rationalDedekindCutValue (measurableRationalCutName f hf) = ⊤ := by
  let C := measurableRationalCutName f hf
  let Q := rationalNameCarrier I
  have hMem (q : ℚ) : (rationalNameTag q ∈ᴮ C) = cutBit f hf q :=
    measurableRationalCutName_mem_tag f hf q
  have hNon : (⨆ q : RandomRationalName I, (q ∈ᴮ Q) ⊓ (q ∈ᴮ C)) = ⊤ := by
    rw [rationalNameCarrier_exists _ bSet.B_ext_mem_left]
    simp only [hMem]
    apply ofSet_iSup_eq_top (cutEvent f) (measurableSet_cutEvent hf)
    apply eq_univ_of_forall
    intro ω
    obtain ⟨q,hq⟩ := exists_rat_lt (f ω)
    exact mem_iUnion.mpr ⟨q,hq⟩
  have hProper : (⨆ q : RandomRationalName I, (q ∈ᴮ Q) ⊓ (q ∈ᴮ C)ᶜ) = ⊤ := by
    rw [rationalNameCarrier_exists _ (bSet.B_ext_neg (h := bSet.B_ext_mem_left))]
    simp only [hMem,cutBit,← ofSet_compl]
    apply ofSet_iSup_eq_top (fun q => (cutEvent f q)ᶜ) (fun q => (measurableSet_cutEvent hf q).compl)
    apply eq_univ_of_forall
    intro ω
    obtain ⟨q,hq⟩ := exists_rat_gt (f ω)
    exact mem_iUnion.mpr ⟨q,not_lt_of_ge hq.le⟩
  have hDown : (⨅ p : RandomRationalName I, (p ∈ᴮ Q) ⟹
      ⨅ q : RandomRationalName I, (q ∈ᴮ Q) ⟹
        ((rationalNameLess p q ⊓ (q ∈ᴮ C)) ⟹ (p ∈ᴮ C))) = ⊤ := by
    have hOuter : bSet.B_ext (fun p => ⨅ q : RandomRationalName I, (q ∈ᴮ Q) ⟹
        ((rationalNameLess p q ⊓ (q ∈ᴮ C)) ⟹ (p ∈ᴮ C))) :=
      bSet.B_ext_iInf (h := fun q => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
        (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_inf (rationalNameLess_congr_left q) bSet.B_ext_const)
          (h₂ := bSet.B_ext_mem_left)))
    have hInner (p : RandomRationalName I) :
        bSet.B_ext (fun q => (rationalNameLess p q ⊓ (q ∈ᴮ C)) ⟹ (p ∈ᴮ C)) :=
      bSet.B_ext_imp (h₁ := bSet.B_ext_inf (rationalNameLess_congr_right p) bSet.B_ext_mem_left)
        (h₂ := bSet.B_ext_const)
    rw [rationalNameCarrier_all _ hOuter]
    refine le_antisymm le_top (le_iInf fun p => ?_)
    rw [rationalNameCarrier_all _ (hInner (rationalNameTag p))]
    apply le_iInf
    intro q
    rw [rationalNameLess_tags,hMem,hMem,← deduction,top_inf_eq]
    by_cases hpq : p < q
    · rw [if_pos hpq,top_inf_eq]
      exact (ofSet_le_iff _ _).mpr (Eventually.of_forall fun ω hq =>
        (show (p : ℝ) < (q : ℝ) by exact_mod_cast hpq).trans hq)
    · rw [if_neg hpq,bot_inf_eq]
      exact bot_le
  have hRounded : (⨅ p : RandomRationalName I, (p ∈ᴮ Q) ⟹ ((p ∈ᴮ C) ⟹
      ⨆ q : RandomRationalName I, (q ∈ᴮ Q) ⊓
        (rationalNameLess p q ⊓ (q ∈ᴮ C)))) = ⊤ := by
    have hOuter : bSet.B_ext (fun p => (p ∈ᴮ C) ⟹
        ⨆ q : RandomRationalName I, (q ∈ᴮ Q) ⊓
          (rationalNameLess p q ⊓ (q ∈ᴮ C))) :=
      bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ :=
        bSet.B_ext_iSup (h := fun q => bSet.B_ext_inf bSet.B_ext_const
          (bSet.B_ext_inf (rationalNameLess_congr_left q) bSet.B_ext_const)))
    have hInner (p : RandomRationalName I) :
        bSet.B_ext (fun q => rationalNameLess p q ⊓ (q ∈ᴮ C)) :=
      bSet.B_ext_inf (rationalNameLess_congr_right p) bSet.B_ext_mem_left
    rw [rationalNameCarrier_all _ hOuter]
    refine le_antisymm le_top (le_iInf fun p => ?_)
    rw [rationalNameCarrier_exists _ (hInner (rationalNameTag p)),hMem,← deduction,top_inf_eq]
    let A (q : ℚ) := if p < q then cutEvent f q else ∅
    have hA (q : ℚ) : MeasurableSet (A q) := by
      unfold A
      split
      · exact measurableSet_cutEvent hf q
      · exact MeasurableSet.empty
    have he (q : ℚ) : rationalNameLess (rationalNameTag p) (rationalNameTag q) ⊓ (rationalNameTag q ∈ᴮ C) =
        ofSet (A q) (hA q) := by
      rw [rationalNameLess_tags,hMem]
      by_cases h : p < q
      · rw [if_pos h,top_inf_eq]
        exact ofSet_congr (if_pos h).symm _ _
      · rw [if_neg h,bot_inf_eq]
        exact ofSet_empty.symm.trans (ofSet_congr (if_neg h).symm _ _)
    simp_rw [he]
    rw [← ofSet_iUnion A hA]
    apply (ofSet_le_iff _ _).mpr
    apply Eventually.of_forall
    intro ω hω
    obtain ⟨q,hpq,hq⟩ := exists_rat_btwn hω
    refine mem_iUnion.mpr ⟨q,?_⟩
    change ω ∈ (if p < q then cutEvent f q else ∅)
    rw [if_pos (by exact_mod_cast hpq)]
    exact hq
  unfold rationalDedekindCutValue
  rw [show (C ⊆ᴮ Q) = ⊤ from top_le_iff.mp (measurableRationalCutName_subset f hf),
    hNon,hProper,hDown,hRounded]
  simp only [inf_top_eq]

/-- The internal open interval is tested by lower-cut membership of the left
endpoint and by a rational below the right endpoint outside the cut. -/
def rationalCutOpenIntervalValue {I : Type} (a b : ℚ) (C : RandomRationalName I) :
    RandomRealProbabilityAlgebra I :=
  (rationalNameTag a ∈ᴮ C) ⊓
    (⨆ q : RandomRationalName I, (q ∈ᴮ rationalNameCarrier I) ⊓
      (rationalNameLess q (rationalNameTag b) ⊓ (q ∈ᴮ C)ᶜ))

/-- The internal open rational interval test is the actual measurable
interval event of the decoded real function. -/
theorem rationalCutOpenIntervalValue_measurable {I : Type} (a b : ℚ) (f : Sample I → ℝ) (hf : Measurable f) :
    rationalCutOpenIntervalValue a b (measurableRationalCutName f hf) =
      ofSet (f ⁻¹' Ioo (a : ℝ) (b : ℝ)) (measurableSet_Ioo.preimage hf) := by
  let C := measurableRationalCutName f hf
  unfold rationalCutOpenIntervalValue
  have hExt : bSet.B_ext (fun q => rationalNameLess q (rationalNameTag b) ⊓ (q ∈ᴮ C)ᶜ) :=
    bSet.B_ext_inf (rationalNameLess_congr_left _) (bSet.B_ext_neg (h := bSet.B_ext_mem_left))
  rw [rationalNameCarrier_exists _ hExt,show (rationalNameTag a ∈ᴮ C) = cutBit f hf a from
    measurableRationalCutName_mem_tag f hf a]
  let A (q : ℚ) := if q < b then (cutEvent f q)ᶜ else ∅
  have hA (q : ℚ) : MeasurableSet (A q) := by
    unfold A
    split
    · exact (measurableSet_cutEvent hf q).compl
    · exact MeasurableSet.empty
  have he (q : ℚ) : rationalNameLess (rationalNameTag q) (rationalNameTag b) ⊓
      (rationalNameTag q ∈ᴮ C)ᶜ = ofSet (A q) (hA q) := by
    rw [rationalNameLess_tags,show (rationalNameTag q ∈ᴮ C) = cutBit f hf q from
      measurableRationalCutName_mem_tag f hf q]
    by_cases h : q < b
    · rw [if_pos h,top_inf_eq,cutBit,← ofSet_compl]
      exact ofSet_congr (if_pos h).symm _ _
    · rw [if_neg h,bot_inf_eq]
      exact ofSet_empty.symm.trans (ofSet_congr (if_neg h).symm _ _)
  simp_rw [he]
  rw [← ofSet_iUnion A hA,cutBit,← ofSet_inter]
  apply ofSet_congr _ _ _
  ext ω
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨q,hq⟩ := mem_iUnion.mp hb
    by_cases h : q < b
    · have hqf : f ω ≤ (q : ℝ) := le_of_not_gt (by simpa only [A,h,if_true] using hq)
      exact ⟨ha,hqf.trans_lt (by exact_mod_cast h)⟩
    · simp only [A,h,if_false,mem_empty_iff_false] at hq
  · intro h
    obtain ⟨q,hfq,hqb⟩ := exists_rat_btwn h.2
    exact ⟨h.1,mem_iUnion.mpr ⟨q,by
      simp only [A,show q < b by exact_mod_cast hqb,if_true]
      exact not_lt_of_ge hfq.le⟩⟩

#print axioms measurableRationalCut_isDedekind
#print axioms rationalCutOpenIntervalValue_measurable

end
