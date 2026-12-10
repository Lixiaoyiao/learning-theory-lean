import A4RationalCoverBudget
import A4RationalNameSupport

/-! An arbitrary named rational-interval list has only countably many
coordinates on which it can cover a named Lebesgue point with valid budget. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Filter
open scoped bSet Flypitch Classical ENNReal

noncomputable section

private theorem eventInf_congr {B : Type*} [CompleteBooleanAlgebra B] {ι : Type*}
    (Γ : B) (u v : ι → B) (h : ∀ i, Γ ⊓ u i = Γ ⊓ v i) :
    Γ ⊓ (⨅ i, u i) = Γ ⊓ (⨅ i, v i) := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_iInf fun i =>
      (inf_le_inf_left Γ (iInf_le u i)).trans ((h i).le.trans inf_le_right))
  · exact le_inf inf_le_left (le_iInf fun i =>
      (inf_le_inf_left Γ (iInf_le v i)).trans ((h i).symm.le.trans inf_le_right))

private theorem eventSup_congr {B : Type*} [CompleteBooleanAlgebra B] {ι : Type*}
    (Γ : B) (u v : ι → B) (h : ∀ i, Γ ⊓ u i = Γ ⊓ v i) :
    Γ ⊓ (⨆ i, u i) = Γ ⊓ (⨆ i, v i) := by
  rw [inf_iSup_eq,inf_iSup_eq]
  exact iSup_congr h

private theorem eventAnd_congr {B : Type*} [BooleanAlgebra B] {Γ y z y' z' : B}
    (hy : Γ ⊓ y = Γ ⊓ y') (hz : Γ ⊓ z = Γ ⊓ z') : Γ ⊓ (y ⊓ z) = Γ ⊓ (y' ⊓ z') := by
  have hh (p q : B) : Γ ⊓ (p ⊓ q) = (Γ ⊓ p) ⊓ (Γ ⊓ q) := by
    apply le_antisymm
    · exact le_inf (inf_le_inf_left _ inf_le_left) (inf_le_inf_left _ inf_le_right)
    · exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
  rw [hh,hh,hy,hz]

private theorem nameEvent_congr {I : Type} {Γ : RandomRealProbabilityAlgebra I}
    {x y : RandomRationalName I} {F : RandomRationalName I → RandomRealProbabilityAlgebra I}
    (h : Γ ≤ (x =ᴮ y)) (hF : bSet.B_ext F) : Γ ⊓ F x = Γ ⊓ F y := by
  have h' : Γ ≤ (y =ᴮ x) := by rwa [bSet.bv_eq_symm]
  exact le_antisymm
    (le_inf inf_le_left ((inf_le_inf_right _ h).trans (hF x y)))
    (le_inf inf_le_left ((inf_le_inf_right _ h').trans (hF y x)))

private theorem budgetEvent_congr {I : Type} {Γ : RandomRealProbabilityAlgebra I}
    {a b c d : ℕ → ℕ → RandomRationalName I}
    (ha : ∀ k n, Γ ≤ (a k n =ᴮ c k n)) (hb : ∀ k n, Γ ≤ (b k n =ᴮ d k n)) :
    Γ ⊓ namedRationalIntervalCoverBudgetValue a b = Γ ⊓ namedRationalIntervalCoverBudgetValue c d := by
  unfold namedRationalIntervalCoverBudgetValue
  refine eventInf_congr _ _ _ (fun k => eventInf_congr _ _ _ (fun m =>
    eventSup_congr _ _ _ (fun p => eventInf_congr _ _ _ (fun n => eventAnd_congr ?_ ?_))))
  · exact nameEvent_congr (ha k n) bSet.B_ext_bv_eq_left
  · exact nameEvent_congr (hb k n) bSet.B_ext_bv_eq_left

private theorem coveredEvent_congr {I : Type} {Γ : RandomRealProbabilityAlgebra I}
    {a b c d : ℕ → ℕ → RandomRationalName I}
    (ha : ∀ k n, Γ ≤ (a k n =ᴮ c k n)) (hb : ∀ k n, Γ ≤ (b k n =ᴮ d k n))
    (C : RandomRationalName I) :
    Γ ⊓ namedRationalIntervalCoverValue a b C = Γ ⊓ namedRationalIntervalCoverValue c d C := by
  unfold namedRationalIntervalCoverValue namedRationalCutOpenIntervalValue
  refine eventInf_congr _ _ _ (fun k => eventSup_congr _ _ _ (fun n => eventAnd_congr ?_ ?_))
  · exact nameEvent_congr (ha k n) bSet.B_ext_mem_left
  · refine eventSup_congr _ _ _ (fun q => eventAnd_congr rfl (eventAnd_congr ?_ rfl))
    exact nameEvent_congr (hb k n) (rationalNameLess_congr_right q)

private theorem namedCoverValue_measurable {I : Type} (a b : (I → ℕ → Bool) → ℕ → ℕ → ℚ)
    (ha : ∀ k n, Measurable fun ω => (a ω k n : ℝ))
    (hb : ∀ k n, Measurable fun ω => (b ω k n : ℝ)) (f : (I → ℕ → Bool) → ℝ) (hf : Measurable f) :
    ∃ h : MeasurableSet {ω | f ω ∈ rationalIntervalCoveredSet (a ω) (b ω)},
      namedRationalIntervalCoverValue
        (fun k n => measurableRationalValueName (fun ω => a ω k n) (ha k n))
        (fun k n => measurableRationalValueName (fun ω => b ω k n) (hb k n))
        (measurableRationalCutName f hf) = ofSet _ h := by
  let E (k n : ℕ) : Set (I → ℕ → Bool) := {ω | (a ω k n : ℝ) < f ω ∧ f ω < (b ω k n : ℝ)}
  have hE (k n : ℕ) : MeasurableSet (E k n) :=
    (measurableSet_lt (ha k n) hf).inter (measurableSet_lt hf (hb k n))
  have hU (k : ℕ) : MeasurableSet (⋃ n, E k n) := MeasurableSet.iUnion (hE k)
  have hEq : (⋂ k, ⋃ n, E k n) = {ω | f ω ∈ rationalIntervalCoveredSet (a ω) (b ω)} := by
    ext ω
    simp only [mem_iInter,mem_iUnion,E,mem_setOf_eq,rationalIntervalCoveredSet,mem_Ioo]
  have h : MeasurableSet {ω | f ω ∈ rationalIntervalCoveredSet (a ω) (b ω)} :=
    hEq ▸ MeasurableSet.iInter hU
  refine ⟨h,?_⟩
  unfold namedRationalIntervalCoverValue
  simp_rw [namedRationalCutOpenIntervalValue_measurable]
  change (⨅ k, ⨆ n, (ofSet (E k n) (hE k n) : RandomRealProbabilityAlgebra I)) = ofSet _ h
  have hUnion (k : ℕ) : (⨆ n, (ofSet (E k n) (hE k n) : RandomRealProbabilityAlgebra I)) =
      ofSet (⋃ n, E k n) (hU k) := (ofSet_iUnion (E k) (hE k)).symm
  simp_rw [hUnion]
  rw [← ofSet_iInter (fun k => ⋃ n, E k n) hU]
  exact ofSet_congr hEq _ h

set_option maxHeartbeats 1000000 in
/-- Every pair of countable arrays of Boolean rational endpoint names has
countable support outside which no named Lebesgue point belongs to the cover
on its length-budget event. -/
theorem arbitraryRationalCover_fresh {I : Type} (a b : ℕ → ℕ → RandomRationalName I)
    (ha : ∀ k n, (a k n ∈ᴮ rationalNameCarrier I) = ⊤)
    (hb : ∀ k n, (b k n ∈ᴮ rationalNameCarrier I) = ⊤) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      namedRationalIntervalCoverBudgetValue a b ⊓
        namedRationalIntervalCoverValue a b (randomLebesgueCutName j) = ⊥ := by
  let x (p : Bool × ℕ × ℕ) := if p.1 then a p.2.1 p.2.2 else b p.2.1 p.2.2
  have hx (p : Bool × ℕ × ℕ) : (x p ∈ᴮ rationalNameCarrier I) = ⊤ := by
    cases h : p.1 <;> simp only [x,h,Bool.false_eq_true,if_false,if_true,ha,hb]
  obtain ⟨S,hS,read,hm,hRead⟩ := rationalNames_have_countable_support x hx
  let l (v : S → ℕ → Bool) (k n : ℕ) := read (true,k,n) v
  let r (v : S → ℕ → Bool) (k n : ℕ) := read (false,k,n) v
  have hl (k n : ℕ) : Measurable fun v => (l v k n : ℝ) := hm (true,k,n)
  have hr (k n : ℕ) : Measurable fun v => (r v k n : ℝ) := hm (false,k,n)
  let L (ω : I → ℕ → Bool) := l (S.restrict ω)
  let R (ω : I → ℕ → Bool) := r (S.restrict ω)
  have hL (k n : ℕ) : Measurable fun ω => (L ω k n : ℝ) := (hl k n).comp (Set.measurable_restrict S)
  have hR (k n : ℕ) : Measurable fun ω => (R ω k n : ℝ) := (hr k n).comp (Set.measurable_restrict S)
  let c (k n : ℕ) := measurableRationalValueName (fun ω => L ω k n) (hL k n)
  let d (k n : ℕ) := measurableRationalValueName (fun ω => R ω k n) (hR k n)
  have hc (k n : ℕ) : (⊤ : RandomRealProbabilityAlgebra I) ≤ (a k n =ᴮ c k n) := by
    rw [← hRead (true,k,n)]
    exact le_rfl
  have hd (k n : ℕ) : (⊤ : RandomRealProbabilityAlgebra I) ≤ (b k n =ᴮ d k n) := by
    rw [← hRead (false,k,n)]
    exact le_rfl
  obtain ⟨hBS,_⟩ := namedRationalIntervalCoverBudgetValue_measurable l r hl hr
  obtain ⟨hB,hBudget⟩ := namedRationalIntervalCoverBudgetValue_measurable L R hL hR
  refine ⟨S,hS,fun j hj => ?_⟩
  have hEqV := budgetEvent_congr hc hd
  have hEqC := coveredEvent_congr hc hd (randomLebesgueCutName j)
  simp only [top_inf_eq] at hEqV hEqC
  let f := coordinateRationalPoint j
  have hf : Measurable f := (coordinateRationalPoint_measurePreserving j).measurable
  obtain ⟨hC,hCover⟩ := namedCoverValue_measurable L R hL hR f hf
  let Z : Set ((S → ℕ → Bool) × (ℕ → Bool)) :=
    {p | rationalIntervalCoverBudget (l p.1) (r p.1)} ∩
      {p | fairRationalPoint p.2 ∈ rationalIntervalCoveredSet (l p.1) (r p.1)}
  have hF : Measurable (fun p : (S → ℕ → Bool) × (ℕ → Bool) => fairRationalPoint p.2) :=
    fairRationalPoint_measurePreserving.measurable.comp measurable_snd
  have hPred (k n : ℕ) : MeasurableSet {p : (S → ℕ → Bool) × (ℕ → Bool) |
      (l p.1 k n : ℝ) < fairRationalPoint p.2 ∧ fairRationalPoint p.2 < (r p.1 k n : ℝ)} :=
    (measurableSet_lt ((hl k n).comp measurable_fst) hF).inter
      (measurableSet_lt hF ((hr k n).comp measurable_fst))
  have hZ : MeasurableSet Z := by
    refine (hBS.preimage measurable_fst).inter ?_
    convert MeasurableSet.iInter (fun k => MeasurableSet.iUnion (hPred k)) using 1
    ext p
    simp only [rationalIntervalCoveredSet,mem_setOf_eq,mem_iInter,mem_iUnion,mem_Ioo]
  have hNull : ∀ᵐ v ∂randomRealProductMeasure S,
      fairBinaryRealMeasure (Prod.mk v ⁻¹' Z) = 0 := by
    apply Eventually.of_forall
    intro v
    by_cases hv : rationalIntervalCoverBudget (l v) (r v)
    · apply measure_mono_null _ (rationalIntervalCoveredSet_fair_preimage_zero hv)
      exact fun _ hω => hω.2
    · have hEmpty : Prod.mk v ⁻¹' Z = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h => hv h.1)
      rw [hEmpty,measure_empty]
  have hBot := randomRealFresh_null_event_eq_bot S j hj hZ hNull
  rw [hEqV,hEqC]
  change namedRationalIntervalCoverBudgetValue c d ⊓
    namedRationalIntervalCoverValue c d (measurableRationalCutName f hf) = ⊥
  rw [hBudget,hCover,← ofSet_inter hB hC,← hBot]
  apply ofSet_congr _ _ _
  rfl

#print axioms arbitraryRationalCover_fresh

set_option maxHeartbeats 1000000 in
/-- The fresh-coordinate conclusion also holds under a Boolean condition
forcing endpoint membership and the length budget. -/
theorem rationalCover_fresh_under_condition {I : Type} (Γ : RandomRealProbabilityAlgebra I)
    (a b : ℕ → ℕ → RandomRationalName I)
    (ha : ∀ k n, Γ ≤ (a k n ∈ᴮ rationalNameCarrier I))
    (hb : ∀ k n, Γ ≤ (b k n ∈ᴮ rationalNameCarrier I))
    (hBudget : Γ ≤ namedRationalIntervalCoverBudgetValue a b) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      Γ ⊓ namedRationalIntervalCoverValue a b (randomLebesgueCutName j) = ⊥ := by
  let forceRational (x : RandomRationalName I) :=
    bSet.two_term_mixture Γ Γᶜ (inf_compl_eq_bot : Γ ⊓ Γᶜ = ⊥) x (rationalNameTag 0)
  have hMix (x : RandomRationalName I) :=
    bSet.mixing_lemma_two_term Γ Γᶜ (inf_compl_eq_bot : Γ ⊓ Γᶜ = ⊥) x (rationalNameTag 0)
  have hOn (x : RandomRationalName I) : Γ ≤ (forceRational x =ᴮ x) := (hMix x).1
  have hOff (x : RandomRationalName I) : Γᶜ ≤ (forceRational x =ᴮ rationalNameTag 0) := (hMix x).2
  have hTag : (⊤ : RandomRealProbabilityAlgebra I) ≤ (rationalNameTag 0 ∈ᴮ rationalNameCarrier I) :=
    bSet.mem_mk' (rationalNameCarrier I) (0 : ℚ)
  have hAll (x : RandomRationalName I) (hx : Γ ≤ (x ∈ᴮ rationalNameCarrier I)) :
      (forceRational x ∈ᴮ rationalNameCarrier I) = ⊤ := by
    apply le_antisymm le_top
    rw [← sup_compl_eq_top (x := Γ)]
    exact sup_le
      (bSet.bv_rw' (hOn x) (h_congr := bSet.B_ext_mem_left) (H_new := hx))
      (bSet.bv_rw' (hOff x) (h_congr := bSet.B_ext_mem_left) (H_new := le_top.trans hTag))
  let c (k n : ℕ) := forceRational (a k n)
  let d (k n : ℕ) := forceRational (b k n)
  have hc (k n : ℕ) : Γ ≤ (c k n =ᴮ a k n) := hOn _
  have hd (k n : ℕ) : Γ ≤ (d k n =ᴮ b k n) := hOn _
  have hBudget' : Γ ≤ namedRationalIntervalCoverBudgetValue c d := calc
    Γ = Γ ⊓ namedRationalIntervalCoverBudgetValue a b := (inf_eq_left.mpr hBudget).symm
    _ = Γ ⊓ namedRationalIntervalCoverBudgetValue c d := (budgetEvent_congr hc hd).symm
    _ ≤ _ := inf_le_right
  obtain ⟨S,hS,h⟩ := arbitraryRationalCover_fresh c d
    (fun k n => hAll _ (ha k n)) (fun k n => hAll _ (hb k n))
  refine ⟨S,hS,fun j hj => ?_⟩
  rw [← coveredEvent_congr hc hd]
  exact le_antisymm ((inf_le_inf_right _ hBudget').trans_eq (h j hj)) bot_le

#print axioms rationalCover_fresh_under_condition

end
