import A4RationalRandomPoint

/-! Names and interval evaluations for measurable, possibly varying rational endpoints. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory
open scoped bSet Flypitch Classical

noncomputable section

private abbrev Sample (I : Type) := I → ℕ → Bool

theorem measurableSet_ratFiber {I : Type} {a : Sample I → ℚ}
    (ha : Measurable fun ω => (a ω : ℝ)) (q : ℚ) : MeasurableSet {ω | a ω = q} := by
  simpa only [Rat.cast_injective.eq_iff] using measurableSet_eq_fun ha (measurable_const (a := (q : ℝ)))

def rationalValueBit {I : Type} (a : Sample I → ℚ)
    (ha : Measurable fun ω => (a ω : ℝ)) (q : ℚ) : RandomRealProbabilityAlgebra I :=
  ofSet {ω | a ω = q} (measurableSet_ratFiber ha q)

/-- The mixture of all checked rational endpoints along the fibers of a
measurable rational-valued function. -/
def measurableRationalValueName {I : Type} (a : Sample I → ℚ)
    (ha : Measurable fun ω => (a ω : ℝ)) : RandomRationalName I :=
  bSet.mixture (rationalValueBit a ha) rationalNameTag

theorem rationalValueBit_forces_tag {I : Type} (a : Sample I → ℚ)
    (ha : Measurable fun ω => (a ω : ℝ)) (q : ℚ) :
    rationalValueBit a ha q ≤ (measurableRationalValueName a ha =ᴮ rationalNameTag q) := by
  apply bSet.mixing_lemma'
  intro p r
  by_cases he : p = r
  · subst r
    exact le_top.trans bSet.bv_refl
  · rw [rationalNameTag_neq he]
    change ofSet {ω | a ω = p} _ ⊓ ofSet {ω | a ω = r} _ ≤ ⊥
    rw [← ofSet_inter]
    have h : ({ω | a ω = p} : Set (Sample I)) ∩ {ω | a ω = r} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun _ h => he (h.1.symm.trans h.2)
    exact ((ofSet_congr h _ MeasurableSet.empty).trans ofSet_empty).le

theorem iSup_rationalValueBit {I : Type} (a : Sample I → ℚ)
    (ha : Measurable fun ω => (a ω : ℝ)) : (⨆ q, rationalValueBit a ha q) = ⊤ := by
  unfold rationalValueBit
  rw [← ofSet_iUnion]
  have h : (⋃ q : ℚ, {ω : Sample I | a ω = q}) = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨a ω,rfl⟩
  exact (ofSet_congr h _ MeasurableSet.univ).trans ofSet_univ

private theorem inf_eq_of_forces_eq {I : Type} {Γ : RandomRealProbabilityAlgebra I}
    {x y : RandomRationalName I} {F : RandomRationalName I → RandomRealProbabilityAlgebra I}
    (h : Γ ≤ (x =ᴮ y)) (hF : bSet.B_ext F) : Γ ⊓ F x = Γ ⊓ F y := by
  have h' : Γ ≤ (y =ᴮ x) := by rwa [bSet.bv_eq_symm]
  exact le_antisymm
    (le_inf inf_le_left ((inf_le_inf_right _ h).trans (hF x y)))
    (le_inf inf_le_left ((inf_le_inf_right _ h').trans (hF y x)))

theorem measurableRationalValueName_in_carrier {I : Type} (a : Sample I → ℚ)
    (ha : Measurable fun ω => (a ω : ℝ)) :
    (measurableRationalValueName a ha ∈ᴮ rationalNameCarrier I) = ⊤ := by
  apply le_antisymm le_top
  have hTag (q : ℚ) : (⊤ : RandomRealProbabilityAlgebra I) ≤ rationalNameTag q ∈ᴮ rationalNameCarrier I :=
    bSet.mem_mk' (rationalNameCarrier I) q
  rw [← iSup_rationalValueBit a ha]
  exact iSup_le fun q => bSet.bv_rw' (rationalValueBit_forces_tag a ha q)
    (h_congr := bSet.B_ext_mem_left) (H_new := le_top.trans (hTag q))

/-- An open cut interval with arbitrary Boolean rational endpoint names. -/
def namedRationalCutOpenIntervalValue {I : Type} (a b C : RandomRationalName I) :
    RandomRealProbabilityAlgebra I :=
  (a ∈ᴮ C) ⊓ ⨆ q : RandomRationalName I, (q ∈ᴮ rationalNameCarrier I) ⊓
    (rationalNameLess q b ⊓ (q ∈ᴮ C)ᶜ)

private theorem namedInterval_left_ext {I : Type} (b C : RandomRationalName I) :
    bSet.B_ext (fun a => namedRationalCutOpenIntervalValue a b C) :=
  bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_const

private theorem namedInterval_right_ext {I : Type} (a C : RandomRationalName I) :
    bSet.B_ext (fun b => namedRationalCutOpenIntervalValue a b C) :=
  bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun q =>
    bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_inf (rationalNameLess_congr_right q) bSet.B_ext_const)))

/-- An open interval with measurable endpoints has exactly its joint
comparison-event probability value in the Boolean model. -/
theorem namedRationalCutOpenIntervalValue_measurable {I : Type}
    (a b : Sample I → ℚ) (ha : Measurable fun ω => (a ω : ℝ)) (hb : Measurable fun ω => (b ω : ℝ))
    (f : Sample I → ℝ) (hf : Measurable f) :
    namedRationalCutOpenIntervalValue (measurableRationalValueName a ha)
      (measurableRationalValueName b hb) (measurableRationalCutName f hf) =
      ofSet {ω | (a ω : ℝ) < f ω ∧ f ω < (b ω : ℝ)}
        ((measurableSet_lt ha hf).inter (measurableSet_lt hf hb)) := by
  let C := measurableRationalCutName f hf
  let A := measurableRationalValueName a ha
  let B := measurableRationalValueName b hb
  let v := namedRationalCutOpenIntervalValue A B C
  let E (q : ℚ × ℚ) := {ω : Sample I | a ω = q.1 ∧ b ω = q.2} ∩ f ⁻¹' Ioo (q.1 : ℝ) (q.2 : ℝ)
  have hE (q : ℚ × ℚ) : MeasurableSet (E q) :=
    ((measurableSet_ratFiber ha q.1).inter (measurableSet_ratFiber hb q.2)).inter
      (measurableSet_Ioo.preimage hf)
  have hpart : (⨆ q : ℚ × ℚ, rationalValueBit a ha q.1 ⊓ rationalValueBit b hb q.2) = ⊤ := by
    rw [← iSup_inf_iSup,iSup_rationalValueBit,iSup_rationalValueBit,top_inf_eq]
  have hVal (q : ℚ × ℚ) : (rationalValueBit a ha q.1 ⊓ rationalValueBit b hb q.2) ⊓ v =
      ofSet (E q) (hE q) := by
    have ha' : rationalValueBit a ha q.1 ⊓ rationalValueBit b hb q.2 ≤ (A =ᴮ rationalNameTag q.1) :=
      inf_le_left.trans (rationalValueBit_forces_tag a ha q.1)
    have hb' : rationalValueBit a ha q.1 ⊓ rationalValueBit b hb q.2 ≤ (B =ᴮ rationalNameTag q.2) :=
      inf_le_right.trans (rationalValueBit_forces_tag b hb q.2)
    change _ ⊓ namedRationalCutOpenIntervalValue A B C = _
    rw [inf_eq_of_forces_eq ha' (namedInterval_left_ext B C),
      inf_eq_of_forces_eq hb' (namedInterval_right_ext (rationalNameTag q.1) C)]
    change _ ⊓ rationalCutOpenIntervalValue q.1 q.2 (measurableRationalCutName f hf) = _
    rw [rationalCutOpenIntervalValue_measurable]
    simp only [rationalValueBit,← ofSet_inter]
    rfl
  change v = _
  rw [← top_inf_eq v,← hpart,iSup_inf_eq]
  simp_rw [hVal]
  rw [← ofSet_iUnion E hE]
  apply ofSet_congr _ _ _
  ext ω
  constructor
  · intro h
    obtain ⟨q,hq,hInterval⟩ := mem_iUnion.mp h
    change (a ω : ℝ) < f ω ∧ f ω < (b ω : ℝ)
    rw [hq.1,hq.2]
    exact hInterval
  · intro h
    exact mem_iUnion.mpr ⟨(a ω,b ω),⟨rfl,rfl⟩,h⟩

#print axioms measurableRationalValueName_in_carrier
#print axioms namedRationalCutOpenIntervalValue_measurable

end
