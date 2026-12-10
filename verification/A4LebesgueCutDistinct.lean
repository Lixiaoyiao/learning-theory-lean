import A4RationalNullCovers

/-! The Lebesgue names at distinct coordinates are distinct inside the random model. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Filter
open scoped bSet Flypitch Classical

noncomputable section

private theorem fairRationalPoint_preimage_singleton_zero (x : ℝ) :
    fairBinaryRealMeasure (fairRationalPoint ⁻¹' {x}) = 0 := by
  have h := fairRationalPoint_measurePreserving
  rw [← Measure.map_apply h.measurable (measurableSet_singleton x),h.map_eq,
    Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (measure_singleton x)

/-- Different decoded Lebesgue coordinates agree with probability zero. -/
theorem coordinateRationalPoint_ae_distinct {I : Type} {i j : I} (hij : i ≠ j) :
    ∀ᵐ ω ∂randomRealProductMeasure I, coordinateRationalPoint i ω ≠ coordinateRationalPoint j ω := by
  let S : Set I := {i}
  let k : S := ⟨i,mem_singleton i⟩
  let A : Set ((S → ℕ → Bool) × (ℕ → Bool)) :=
    {p | fairRationalPoint (p.1 k) = fairRationalPoint p.2}
  have hf := fairRationalPoint_measurePreserving.measurable
  have hA : MeasurableSet A := measurableSet_eq_fun
    (hf.comp ((measurable_pi_apply k).comp measurable_fst)) (hf.comp measurable_snd)
  have hNull : ∀ᵐ v ∂randomRealProductMeasure S, fairBinaryRealMeasure (Prod.mk v ⁻¹' A) = 0 := by
    apply Eventually.of_forall
    intro v
    have hEq : Prod.mk v ⁻¹' A = fairRationalPoint ⁻¹' {fairRationalPoint (v k)} := by
      ext y
      simp only [A,mem_preimage,mem_setOf_eq,mem_singleton_iff,eq_comm]
    rw [hEq,fairRationalPoint_preimage_singleton_zero]
  have h := infinitePi_fresh_coordinate_avoids_null_sections
    (fun _ : I => fairBinaryRealMeasure) S j
      (by simpa only [S,mem_singleton_iff] using Ne.symm hij) hA hNull
  apply ae_iff.mpr
  simpa only [A,k,mem_setOf_eq,ne_eq,not_not,coordinateRationalPoint] using h

private theorem real_eq_of_forall_rat_lt_iff (x y : ℝ)
    (h : ∀ q : ℚ, (q : ℝ) < x ↔ (q : ℝ) < y) : x = y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn hxy
    exact (hxq.not_gt ((h q).mpr hqy)).elim
  · rfl
  · obtain ⟨q,hyq,hqx⟩ := exists_rat_btwn hyx
    exact (hyq.not_gt ((h q).mp hqx)).elim

theorem measurableRationalCutName_eq_le {I : Type} (f g : (I → ℕ → Bool) → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    (measurableRationalCutName f hf =ᴮ measurableRationalCutName g hg) ≤
      (ofSet {ω | f ω = g ω} (measurableSet_eq_fun hf hg) : RandomRealProbabilityAlgebra I) := by
  let μ := randomRealProductMeasure I
  let F := measurableRationalCutName f hf
  let G := measurableRationalCutName g hg
  let e := (F =ᴮ G)
  obtain ⟨A,hA,hEq⟩ := e.property
  have he : (ofSet A hA : RandomRealProbabilityAlgebra I) = e := Subtype.ext hEq
  have hComp (q : ℚ) : ∀ᵐ ω ∂μ, ω ∈ A → ((q : ℝ) < f ω ↔ (q : ℝ) < g ω) := by
    let X : Set (I → ℕ → Bool) := {ω | (q : ℝ) < f ω}
    let Y : Set (I → ℕ → Bool) := {ω | (q : ℝ) < g ω}
    have hX : MeasurableSet X := measurableSet_lt measurable_const hf
    have hY : MeasurableSet Y := measurableSet_lt measurable_const hg
    have hF : (rationalNameTag q ∈ᴮ F) = ofSet X hX := measurableRationalCutName_mem_tag f hf q
    have hG : (rationalNameTag q ∈ᴮ G) = ofSet Y hY := measurableRationalCutName_mem_tag g hg q
    have hForward : (ofSet (A ∩ X) (hA.inter hX) : RandomRealProbabilityAlgebra I) ≤ ofSet Y hY := by
      rw [ofSet_inter hA hX,he,← hF,← hG]
      exact bSet.B_ext_mem_right F G
    have hReverse : (ofSet (A ∩ Y) (hA.inter hY) : RandomRealProbabilityAlgebra I) ≤ ofSet X hX := by
      rw [ofSet_inter hA hY,he,← hF,← hG,show e = (G =ᴮ F) from bSet.bv_eq_symm]
      exact bSet.B_ext_mem_right G F
    filter_upwards [(ofSet_le_iff (μ := μ) _ _).mp hForward,
      (ofSet_le_iff (μ := μ) _ _).mp hReverse] with ω h₁ h₂ hω
    exact ⟨fun h => h₁ ⟨hω,h⟩,fun h => h₂ ⟨hω,h⟩⟩
  change e ≤ _
  rw [← he]
  apply (ofSet_le_iff (μ := μ) _ _).mpr
  filter_upwards [ae_all_iff.mpr hComp] with ω hω hmem
  exact real_eq_of_forall_rat_lt_iff (f ω) (g ω) (fun q => hω q hmem)

/-- Distinct random coordinates force distinct named Dedekind cuts. -/
theorem randomLebesgueCutName_distinct {I : Type} {i j : I} (hij : i ≠ j) :
    (randomLebesgueCutName i =ᴮ randomLebesgueCutName j) = ⊥ := by
  let f := coordinateRationalPoint i
  let g := coordinateRationalPoint j
  have hf : Measurable f := (coordinateRationalPoint_measurePreserving i).measurable
  have hg : Measurable g := (coordinateRationalPoint_measurePreserving j).measurable
  have hZero : randomRealProductMeasure I {ω | f ω = g ω} = 0 := by
    simpa only [ae_iff,ne_eq,not_not] using (coordinateRationalPoint_ae_distinct hij)
  apply le_antisymm _ bot_le
  exact (measurableRationalCutName_eq_le f g hf hg).trans
    ((ofSet_eq_bot_iff (measurableSet_eq_fun hf hg)).mpr hZero).le

#print axioms coordinateRationalPoint_ae_distinct
#print axioms randomLebesgueCutName_distinct

end
