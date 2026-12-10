import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleActualProduct

/-! Bound the outer probability of an error of the actual product decoder. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

def productErrorEvent {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (h : Fin r → Target T) :
    Set (ProductTrain r n × (Fin r → Input)) :=
  {p | productPrediction e (productRecords h p.1) p.2 ≠ fun i => targetLabel (h i) (p.2 i)}

abbrev productTestLaw (a : Weights) (r : ℕ) : Measure (Fin r → Input) :=
  Measure.pi (fun _ => inputLaw a)

private theorem productTrain_support_ae (a : Weights) (r n : ℕ) :
    ∀ᵐ xs ∂productTrainLaw a r n, ∀ i j,
      xs i j = anchor ∨ (xs i j).1 = 1 ∨ (xs i j).1 = 2 := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  have hm : MeasurePreserving (fun xs : ProductTrain r n => xs i j)
      (productTrainLaw a r n) (inputLaw a) :=
    (measurePreserving_eval (μ := fun _ : Fin (n+1) => inputLaw a) j).comp
      (measurePreserving_eval (μ := fun _ : Fin r => Measure.pi fun _ : Fin (n+1) => inputLaw a) i)
  exact hm.quasiMeasurePreserving.ae (inputLaw_cases_ae a)

private theorem exists_identified_maximum_or_no_constant {T : Set G} {r : ℕ}
    (e : PrefixOrder T) (h : Fin r → Target T) :
    (∃ j t, h j = .inl t ∧ ∀ i u, h i = .inl u → e u ≤ e t) ∨
      ∀ i t, h i ≠ .inl t := by
  classical
  let f (i : Fin r) : Finset (nullIdealUniformity haar).ord.ToType := match h i with
    | .inl t => {e t}
    | .inr _ => ∅
  let S := Finset.univ.biUnion f
  by_cases he : S.Nonempty
  · have hm := Finset.max'_mem S he
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
    cases hJ : h j with
    | inr s => simp [f,hJ] at hj
    | inl t =>
      have hTop : S.max' he = e t := by simpa [f,hJ] using hj
      refine Or.inl ⟨j,t,hJ,fun i u hi => ?_⟩
      have hu : e u ∈ S := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [f,hi]⟩
      exact (S.le_max' _ hu).trans_eq hTop
  · refine Or.inr (fun i t ht => he ⟨e t,?_⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [f,ht]⟩

private def someAnchorOnly (r n : ℕ) : Set (ProductTrain r n) :=
  ⋃ i : Fin r, (Function.eval i) ⁻¹' allAnchors n

private theorem allAnchors_measurable (n : ℕ) : MeasurableSet (allAnchors n) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_singleton _)

private theorem someAnchorOnly_measurable (r n : ℕ) : MeasurableSet (someAnchorOnly r n) :=
  MeasurableSet.iUnion (fun i => (measurable_pi_apply i) (allAnchors_measurable n))

private theorem someAnchorOnly_measure_le (a : Weights) (r n : ℕ) :
    productTrainLaw a r n (someAnchorOnly r n) ≤ (r : ℝ≥0∞)*a.w^(n+1) := by
  unfold someAnchorOnly
  refine (measure_iUnion_le _).trans_eq ?_
  have h (i : Fin r) : productTrainLaw a r n ((Function.eval i) ⁻¹' allAnchors n) = a.w^(n+1) := by
    have hMP := measurePreserving_eval (μ := fun _ : Fin r => Measure.pi fun _ : Fin (n+1) => inputLaw a) i
    rw [hMP.measure_preimage (allAnchors_measurable n).nullMeasurableSet,allAnchors_probability]
  simp only [h,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private def columnFailureWithoutAnchors {r n : ℕ} (j : Fin r) : Set (ProductTrain r n) :=
  {xs | ¬ identifies (xs j) ∧ xs j ∉ allAnchors n}

private theorem columnFailure_measurable {r n : ℕ} (j : Fin r) :
    MeasurableSet (columnFailureWithoutAnchors (n := n) j) := by
  have hm : Measurable (fun xs : ProductTrain r n => xs j) := measurable_pi_apply j
  exact hm ((measurableSet_identifies n).compl.inter (allAnchors_measurable n).compl)

private theorem columnFailure_measure_le (a : Weights) {r n : ℕ} (j : Fin r) :
    productTrainLaw a r n (columnFailureWithoutAnchors (n := n) j) ≤
      ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) := by
  let B : Set (Fin (n+1) → Input) := {xs | ¬ identifies xs ∧ xs ∉ allAnchors n}
  have hM : MeasurableSet B := (measurableSet_identifies n).compl.inter (allAnchors_measurable n).compl
  change productTrainLaw a r n ((Function.eval j) ⁻¹' B) ≤ _
  have hMP := measurePreserving_eval (μ := fun _ : Fin r => Measure.pi fun _ : Fin (n+1) => inputLaw a) j
  rw [hMP.measure_preimage hM.nullMeasurableSet,← exactlyOneCircle_probability]
  apply measure_mono_ae
  filter_upwards [identifies_failure_ae_contained a n] with xs h hx
  exact (h hx.1).resolve_left hx.2

/-- On a fixed target tuple, the exceptional measurable training event
can be chosen with the stated bound on its mass. -/
theorem productPrediction_bad_training_bound (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (he : ∀ t : T, haar (orderedPrefix e t) = 0)
    (h : Fin r → Target T) :
    ∃ bad : Set (ProductTrain r n), MeasurableSet bad ∧
      productTrainLaw a r n bad ≤ ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) + (r : ℝ≥0∞)*a.w^(n+1) ∧
      ∀ᵐ xs ∂productTrainLaw a r n, xs ∉ bad →
        ∀ z, productPrediction e (productRecords h xs) z = fun i => targetLabel (h i) (z i) := by
  classical
  have hAE := productPrediction_ae_good_input a (n := n) e he h
  have hs := productTrain_support_ae a r n
  rcases exists_identified_maximum_or_no_constant e h with ⟨j,t,ht,hMax⟩ | hNone
  · let bad := someAnchorOnly r n ∪ columnFailureWithoutAnchors (n := n) j
    refine ⟨bad,(someAnchorOnly_measurable r n).union (columnFailure_measurable j),?_,?_⟩
    · have hb := add_le_add (someAnchorOnly_measure_le a r n) (columnFailure_measure_le a (n := n) j)
      exact (measure_union_le _ _).trans (by simpa only [add_comm] using hb)
    · filter_upwards [hAE,hs] with xs hP hx hn z
      have ha (i) : xs i ∉ allAnchors n := fun hi => hn (Or.inl (mem_iUnion.mpr ⟨i,hi⟩))
      have hid : identifies (xs j) := by
        by_contra hn'
        exact hn (Or.inr ⟨hn',ha j⟩)
      apply hP hx ha _ z
      apply sharedPrefix_contains_of_identified_maximum (h := h) (t := t)
      · have hp := circleSignal_labeled_identified (h j) (xs j)
        simp only [if_pos hid] at hp
        exact ⟨j,hp.trans (congrArg some ht)⟩
      · exact hMax
  · refine ⟨someAnchorOnly r n,someAnchorOnly_measurable r n,?_,?_⟩
    · exact (someAnchorOnly_measure_le a r n).trans le_add_self
    · filter_upwards [hAE,hs] with xs hP hx hn z
      have ha (i) : xs i ∉ allAnchors n := fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩)
      exact hP hx ha (fun i t ht => (hNone i t ht).elim) z

/-- The deterministic decoder's joint training/test error set has outer
probability at most the one-ordinary probability plus the union bound for
all-anchor training columns. -/
theorem productPrediction_outer_error_upper (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (he : ∀ t : T, haar (orderedPrefix e t) = 0)
    (h : Fin r → Target T) :
    ((productTrainLaw a r n).prod (productTestLaw a r)) (productErrorEvent (n := n) e h) ≤
      ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) + (r : ℝ≥0∞)*a.w^(n+1) := by
  classical
  let μ := productTrainLaw a r n
  let ν := productTestLaw a r
  have hMP : MeasurePreserving (Prod.fst : ProductTrain r n × (Fin r → Input) → ProductTrain r n)
      (μ.prod ν) μ := measurePreserving_fst
  obtain ⟨bad,hM,hMass,hGood⟩ := productPrediction_bad_training_bound a (n := n) e he h
  have hμ := hMP.quasiMeasurePreserving.ae hGood
  have hSub : ∀ᵐ p ∂μ.prod ν, p ∈ productErrorEvent e h → p ∈ Prod.fst ⁻¹' bad := by
    filter_upwards [hμ] with p hp hbad
    by_contra hn
    exact hbad (hp hn p.2)
  exact (measure_mono_ae hSub).trans ((hMP.measure_preimage hM.nullMeasurableSet).le.trans hMass)


end

end LeanPapers.DirectSums.Risk.StandardCircle

