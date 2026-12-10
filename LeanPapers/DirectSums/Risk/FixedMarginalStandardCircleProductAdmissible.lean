import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleProductOuter

/-! Targetwise admissibility of the standard circle product decoder. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

private def optionalLabel {T : Set G} (h : Option (Target T)) (z : Input) : Label :=
  h.elim (0,0) (fun t => targetLabel t z)

private def prefixChoice {r : ℕ} {T : Set G}
    (e : PrefixOrder T) (o : Fin r → Signal T) (i : Fin r) : Option (Target T) := by
  classical
  exact match (o i).identified with
    | some h => some h
    | none => match (o i).record with
      | none => none
      | some (x,y) => if hy : y ∈ sharedPrefix e o then
          some (.inl ⟨y,sharedPrefix_subset e o hy⟩)
        else some (.inr (y-x))

private theorem prefixPrediction_eq_optionalLabel {r : ℕ} {T : Set G}
    (e : PrefixOrder T) (o : Fin r → Signal T) (i : Fin r) (z : Input) :
    prefixPrediction e o i z = optionalLabel (prefixChoice e o i) z := by
  classical
  cases hi : (o i).identified with
  | some k => simp [prefixPrediction,prefixChoice,hi,optionalLabel]
  | none =>
    cases hr : (o i).record with
    | none => simp [prefixPrediction,prefixChoice,hi,hr,optionalLabel]
    | some p =>
      obtain ⟨x,y⟩ := p
      by_cases hy : y ∈ sharedPrefix e o <;> simp [prefixPrediction,prefixChoice,hi,hr,hy,optionalLabel]

private theorem optionalLabel_measurable {T : Set G} (h : Option (Target T)) :
    Measurable (optionalLabel h) := by
  cases h
  · exact measurable_const
  · exact targetLabel_measurable _

/-- A prediction by a wrong target can agree away from anchor positions on
at most one circle point, which has no mass. -/
private theorem optionalLabel_agrees_ae (a : Weights) {T : Set G}
    (t : Target T) (o : Option (Target T)) :
    ∀ᵐ z ∂inputLaw a, optionalLabel o z = targetLabel t z ↔ o = some t ∨ z.1 = 0 := by
  classical
  cases o with
  | none =>
    filter_upwards with z
    by_cases h0 : z.1 = 0
    · simp [optionalLabel,targetLabel,h0]
    · have hM : (0,0) ≠ markerLabel t := by
        cases t
        · exact fun he => (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst he)
        · exact fun he => (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.fst he)
      by_cases hr : z.1 = 1
      · simp [optionalLabel,targetLabel,hr,hM]
      · simp [optionalLabel,targetLabel,h0,hr]
  | some k =>
    by_cases hk : k = t
    · subst k
      filter_upwards with z
      simp [optionalLabel]
    have pointwise (z : Input) (hOrd : ∀ x, ordinaryLabel k x = ordinaryLabel t x → z ≠ ordinary x) :
        optionalLabel (some k) z = targetLabel t z ↔ some k = some t ∨ z.1 = 0 := by
      by_cases h0 : z.1 = 0
      · simp [optionalLabel,targetLabel,h0]
      simp only [Option.some.injEq,hk,false_or,h0,iff_false]
      intro hEq
      by_cases h1 : z.1 = 1
      · exact hk (markerLabel_injective (by simpa [optionalLabel,targetLabel,h0,h1] using hEq))
      · have h2 := (show ∀ i : Fin 3, i ≠ 0 → i ≠ 1 → i = 2 by decide) z.1 h0 h1
        have hSame : ordinaryLabel k z.2 = ordinaryLabel t z.2 := by
          simpa [optionalLabel,targetLabel,h0,h1] using hEq
        exact hOrd z.2 hSame (Prod.ext h2 rfl)
    by_cases he : ∃ x, ordinaryLabel k x = ordinaryLabel t x
    · obtain ⟨x,hx⟩ := he
      have hNull : ∀ᵐ z ∂inputLaw a, z ≠ ordinary x := ae_iff.mpr (by
        simpa only [not_not,Set.setOf_eq_eq_singleton] using ordinary_mass_zero a x)
      filter_upwards [hNull] with z hz
      apply pointwise
      intro y hy
      have hxy : y = x := by
        by_contra hn
        exact hk (two_ordinary_values_identify hn hy hx)
      exact hxy.symm ▸ hz
    · filter_upwards with z
      exact pointwise z (fun y hy => (he ⟨y,hy⟩).elim)

private abbrev Status (r : ℕ) := Fin r → Bool × Bool

private def classifySample {r n : ℕ} (xs : ProductTrain r n) : Status r := by
  classical
  exact fun i => (if identifies (xs i) then true else false,
    if ∃ j, (xs i j).1 = 2 then true else false)

private theorem classifySample_measurable (r n : ℕ) :
    Measurable (classifySample (r := r) (n := n)) := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  apply Measurable.prodMk
  · have hm : Measurable (fun xs : ProductTrain r n => xs i) := measurable_pi_apply i
    exact Measurable.ite (hm (measurableSet_identifies n)) measurable_const measurable_const
  · have hEq : {xs : ProductTrain r n | ∃ j, (xs i j).1 = 2} =
        ⋃ j : Fin (n+1), {xs | (xs i j).1 = 2} := by ext xs; simp
    apply Measurable.ite _ measurable_const measurable_const
    rw [hEq]
    exact MeasurableSet.iUnion (fun j => measurableSet_eq_fun
      (measurable_fst.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))) measurable_const)

private def flaggedSignal {r : ℕ} {T : Set G} (h : Fin r → Target T)
    (flags : Status r) (i : Fin r) : Signal T :=
  ⟨if (flags i).1 then some (h i) else none,none⟩

private def flagSuccess {r : ℕ} {T : Set G} (e : PrefixOrder T) (h : Fin r → Target T)
    (flags : Status r) (i : Fin r) : Prop :=
  if (flags i).1 then True else if (flags i).2 then
    match h i with
    | .inr _ => True
    | .inl t => t.val ∈ sharedPrefix e (flaggedSignal h flags)
  else False

private theorem sharedPrefix_eq_flagged {r n : ℕ} {T : Set G} (e : PrefixOrder T)
    (h : Fin r → Target T) (xs : ProductTrain r n) :
    sharedPrefix e (fun j => circleSignal T (productRecords h xs j)) =
      sharedPrefix e (flaggedSignal h (classifySample xs)) := by
  classical
  unfold sharedPrefix
  congr 1
  funext j
  have hj := circleSignal_labeled_identified (h j) (xs j)
  change (circleSignal T (productRecords h xs j)).identified = _ at hj
  rw [hj]
  by_cases hi : identifies (xs j) <;> simp [flaggedSignal,classifySample,hi]

private theorem prefixChoice_labeled_success {r n : ℕ} {T : Set G} (e : PrefixOrder T)
    (h : Fin r → Target T) (xs : ProductTrain r n) (i : Fin r)
    (hAvoid : ∀ j s, h i = .inr s → (xs i j).1 = 2 → (xs i j).2+s ∉ truePrefix e h) :
    prefixChoice e (fun j => circleSignal T (productRecords h xs j)) i = some (h i) ↔
      flagSuccess e h (classifySample xs) i := by
  classical
  let o (j : Fin r) := circleSignal T (productRecords h xs j)
  have hPrefix : sharedPrefix e o = sharedPrefix e (flaggedSignal h (classifySample xs)) :=
    sharedPrefix_eq_flagged e h xs
  have hId : (o i).identified = if identifies (xs i) then some (h i) else none :=
    circleSignal_labeled_identified (h i) (xs i)
  change prefixChoice e o i = some (h i) ↔ _
  by_cases hi : identifies (xs i)
  · simp [prefixChoice,hId,hi,flagSuccess,classifySample]
  · cases hr : (o i).record with
    | none =>
      have hw := (circleSignal_labeled_record_none_iff (h i) (xs i)).mp hr
      simp [prefixChoice,hId,hi,hr,flagSuccess,classifySample,hw]
    | some p =>
      obtain ⟨x,y⟩ := p
      obtain ⟨j,hj,hxj,hy⟩ := circleSignal_labeled_record (h i) (xs i) hr
      have hSome : ∃ j, (xs i j).1 = 2 := ⟨j,hj⟩
      cases hh : h i with
      | inl t =>
        have hyt : y = t.val := by simpa only [hh,ordinaryLabel] using hy
        rw [hyt] at hr
        by_cases hMem : t.val ∈ sharedPrefix e o
        · simp [prefixChoice,hId,hi,hr,hMem,hh,flagSuccess,classifySample,hSome,← hPrefix]
        · simp [prefixChoice,hId,hi,hr,hMem,hh,flagSuccess,classifySample,hSome,← hPrefix]
      | inr s =>
        have hNo : y ∉ sharedPrefix e o := by
          have h0 := hAvoid j s hh hj
          have h1 : y = (xs i j).2+s := by simpa only [hh,ordinaryLabel,hxj] using hy
          exact fun hm => h0 (h1 ▸ (sharedPrefix_subset_truePrefix e o h
            (fun k => circleSignal_realizes (h k) (xs k)) hm))
        have hys : y-x = s := by
          simpa [hh,ordinaryLabel] using congrArg (fun a : G => a-x) hy
        simp [prefixChoice,hId,hi,hr,hNo,hys,hh,flagSuccess,classifySample,hSome]

def productTestError (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (h : Fin r → Target T) (xs : ProductTrain r n) : ℝ≥0∞ := by
  classical
  exact ∫⁻ z, (if productPrediction e (productRecords h xs) z =
    (fun i => targetLabel (h i) (z i)) then 0 else 1 : ℝ≥0∞) ∂productTestLaw a r

private def statusTestError (a : Weights) {T : Set G} {r : ℕ}
    (e : PrefixOrder T) (h : Fin r → Target T) (flags : Status r) : ℝ≥0∞ := by
  classical
  exact ∫⁻ z : Fin r → Input, (if ∀ i, flagSuccess e h flags i ∨ (z i).1 = 0 then 0 else 1 : ℝ≥0∞)
    ∂productTestLaw a r

/-- The completed test loss is an almost-surely finite-pattern function of
training inputs under each fixed target tuple. -/
theorem productTestError_aemeasurable (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (he : ∀ t : T, haar (orderedPrefix e t) = 0)
    (h : Fin r → Target T) :
    AEMeasurable (productTestError (n := n) a e h) (productTrainLaw a r n) := by
  classical
  have hM : Measurable (statusTestError a e h ∘ classifySample (r := r) (n := n)) :=
    (measurable_of_countable _).comp (classifySample_measurable r n)
  apply hM.aemeasurable.congr
  filter_upwards [fixed_translation_avoid_ae a (n := n) e he h] with xs hx
  let o (i : Fin r) := circleSignal T (productRecords h xs i)
  have hm (i : Fin r) : ∀ᵐ z ∂productTestLaw a r,
      (prefixPrediction e o i (z i) = targetLabel (h i) (z i)) ↔
        flagSuccess e h (classifySample xs) i ∨ (z i).1 = 0 := by
    have hz := (measurePreserving_eval (μ := fun _ : Fin r => inputLaw a) i).quasiMeasurePreserving.ae
      (optionalLabel_agrees_ae a (h i) (prefixChoice e o i))
    have heq := prefixChoice_labeled_success e h xs i (hx i)
    filter_upwards [hz] with z hz
    rw [prefixPrediction_eq_optionalLabel,hz]
    exact or_congr heq Iff.rfl
  unfold statusTestError productTestError
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hm] with z hz
  have hk : (productPrediction e (productRecords h xs) z = fun i => targetLabel (h i) (z i)) ↔
      ∀ i, flagSuccess e h (classifySample xs) i ∨ (z i).1 = 0 :=
    ⟨fun hg i => (hz i).mp (congrFun hg i),fun hg => funext (fun i => (hz i).mpr (hg i))⟩
  simp only [hk]

theorem productPrediction_testSection_measurable {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (h : Fin r → Target T) (xs : ProductTrain r n) :
    Measurable (fun z : Fin r → Input =>
      productPrediction e (productRecords h xs) z) := by
  apply measurable_pi_iff.mpr
  intro i
  simp only [productPrediction,prefixPrediction_eq_optionalLabel]
  exact (optionalLabel_measurable _).comp (measurable_pi_apply i)

/-- Iterated test risk under iid product inputs. -/
def productIteratedRisk (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (h : Fin r → Target T) : ℝ≥0∞ :=
  ∫⁻ xs, productTestError a e h xs ∂productTrainLaw a r n

/-- The completed-iterated upper bound for the actual shared-prefix rule. -/
theorem productPrediction_iteratedRisk_upper (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (he : ∀ t : T, haar (orderedPrefix e t) = 0)
    (h : Fin r → Target T) :
    productIteratedRisk (n := n) a e h ≤
      ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) + (r : ℝ≥0∞)*a.w^(n+1) := by
  classical
  obtain ⟨bad,hM,hMass,hGood⟩ := productPrediction_bad_training_bound a (n := n) e he h
  have hTestBound (xs : ProductTrain r n) : productTestError a e h xs ≤ 1 := by
    unfold productTestError
    calc
      _ ≤ ∫⁻ _ : Fin r → Input, (1 : ℝ≥0∞) ∂productTestLaw a r :=
        lintegral_mono (fun _ => by split <;> simp)
      _ = 1 := by simp
  have hAE : ∀ᵐ xs ∂productTrainLaw a r n,
      productTestError a e h xs ≤ bad.indicator (fun _ => 1) xs := by
    filter_upwards [hGood] with xs hg
    by_cases hx : xs ∈ bad
    · rw [indicator_of_mem hx]
      exact hTestBound xs
    · rw [indicator_of_notMem hx]
      simp [productTestError,hg hx]
  calc
    _ ≤ ∫⁻ xs, bad.indicator (fun _ => (1 : ℝ≥0∞)) xs ∂productTrainLaw a r n :=
      lintegral_mono_ae hAE
    _ ≤ _ := by rw [lintegral_indicator_const hM,one_mul]; exact hMass

/-- The standard Borel negative model under the null-ideal gap. The same
concept class and uniform positive constant serve all sample sizes, and its
actual product learner has admissible completed-iterated loss. -/
theorem fixedMarginal_standardCircle_completed_model (a : Weights)
    (hGap : nullIdealUniformity haar < nullIdealCovering haar) :
    ∃ (T : Set G) (e : PrefixOrder T) (c : ℝ≥0∞), haar T ≠ 0 ∧ 0 < c ∧
      (∀ n (r : IidRule n), IidAdmissible a T r →
        ∃ h : Target T, c * (((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n)) ≤ iidRisk a r h) ∧
      ∀ r n (h : Fin r → Target T),
        AEMeasurable (productTestError (n := n) a e h) (productTrainLaw a r n) ∧
        productIteratedRisk (n := n) a e h ≤
          ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) + (r : ℝ≥0∞)*a.w^(n+1) := by
  obtain ⟨T,e,c,hT,hPrefix,hc,hSingle⟩ := fixedMarginal_standardCircle_iid_lower a hGap
  exact ⟨T,e,c,hT,hc,hSingle,fun _ _ h => ⟨productTestError_aemeasurable a e hPrefix h,
    productPrediction_iteratedRisk_upper a e hPrefix h⟩⟩

end

end LeanPapers.DirectSums.Risk.StandardCircle


