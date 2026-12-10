import LeanPapers.DirectSums.Risk.FixedMarginalCofullProductTranslations

/-! Whole-vector losses and the measured marker pattern of the prefix learner. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory Filter Classical
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 700000

local instance measurableSpaceFixedMarginalCofullProductMeasurable : MeasurableSpace G := fixedMarginalCofullIdeal.space

/-- Vector label of the independent targets at a product input. -/
def vectorTargetLabel {r : ℕ} (targets : Fin r → Target) (q : Fin r → Point) : Fin r → Label :=
  fun j => targetLabel (targets j) (q j)

/-- Whole-vector test loss for any fixed predictor. -/
def vectorTestError {r : ℕ} (predict : (Fin r → Point) → Fin r → Label)
    (targets : Fin r → Target) : ℝ≥0∞ :=
  Measure.pi (fun _ : Fin r => marginal) {q | predict q ≠ vectorTargetLabel targets q}

private theorem ordinaryLabel_agreement_unique {s t : Target} (hne : s ≠ t) {x y : G}
    (hx : ordinaryLabel s x = ordinaryLabel t x)
    (hy : ordinaryLabel s y = ordinaryLabel t y) : x = y := by
  cases s with
  | inl a =>
    cases t with
    | inl b =>
      exact False.elim (hne (congrArg Sum.inl (Subtype.ext hx)))
    | inr b =>
      exact add_right_cancel (hx.symm.trans hy)
  | inr a =>
    cases t with
    | inl b =>
      exact add_right_cancel (hx.trans hy.symm)
    | inr b =>
      exact False.elim (hne (congrArg Sum.inr (add_left_cancel hx)))

/-- Different targets agree on a marginally null set of marked inputs. -/
theorem targetLabel_agreement_null {s t : Target} (hne : s ≠ t) :
    marginal {q | targetLabel s q = targetLabel t q} = 0 := by
  classical
  by_cases h : ∃ x : G, ordinaryLabel s x = ordinaryLabel t x
  · obtain ⟨x,hx⟩ := h
    have hs : MeasurableSet ({x} : Set G) :=
      (fixedMarginalCofullIdeal.measurable_space_iff _).mpr
        (Or.inl (cofullSmall_singleton x))
    have hzero : marginal (Sum.inl '' ({x} : Set G)) = 0 := by
      rw [marginal_ordinary_image hs,
        (fixedMarginalCofullIdeal.measure_eq_zero_iff _).mpr (cofullSmall_singleton x),mul_zero]
    apply measure_mono_null _ hzero
    intro q hq
    cases q with
    | inl y =>
      have he : y = x := ordinaryLabel_agreement_unique hne (Sum.inl.inj hq) hx
      subst y
      exact ⟨x,mem_singleton x,rfl⟩
    | inr a => exact False.elim (hne (Sum.inr.inj hq))
  · have he : {q | targetLabel s q = targetLabel t q} = (∅ : Set Point) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro q hq
      cases q with
      | inl x => exact h ⟨x,Sum.inl.inj hq⟩
      | inr a => exact hne (Sum.inr.inj hq)
    rw [he,measure_empty]

/-- Two distinct target vectors agree on a null set in the product test law. -/
theorem vectorTargetLabel_agreement_null {r : ℕ} {s t : Fin r → Target} (hne : s ≠ t) :
    Measure.pi (fun _ : Fin r => marginal)
      {q | vectorTargetLabel s q = vectorTargetLabel t q} = 0 := by
  classical
  have hsome : ∃ j, s j ≠ t j := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j,hj⟩ := hsome
  have he : {q | vectorTargetLabel s q = vectorTargetLabel t q} =
      univ.pi (fun i => {x | targetLabel (s i) x = targetLabel (t i) x}) := by
    ext q
    exact ⟨fun h i _ => congrFun h i,fun h => funext (fun i => h i (mem_univ i))⟩
  rw [he,Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (targetLabel_agreement_null hj)

/-- The test error of one target vector against another is zero or one. -/
theorem vectorTestError_of_target {r : ℕ} (s t : Fin r → Target) :
    vectorTestError (vectorTargetLabel s) t = if s = t then 0 else 1 := by
  classical
  by_cases h : s = t
  · subst t
    simp [vectorTestError]
  · rw [if_neg h]
    exact (measure_of_measure_compl_eq_zero (by
      simpa only [vectorTestError,compl_setOf,not_not] using
        (vectorTargetLabel_agreement_null h))).trans measure_univ

/-- The two whole-vector test losses of a common predictor sum to at
least one whenever the target vectors differ. -/
theorem vectorTestError_pair_ge_one {r : ℕ} {s t : Fin r → Target}
    (p : (Fin r → Point) → Fin r → Label) (h : s ≠ t) :
    (1 : ℝ≥0∞) ≤ vectorTestError p s + vectorTestError p t := by
  classical
  let μ := Measure.pi (fun _ : Fin r => marginal)
  let E := {q | vectorTargetLabel s q = vectorTargetLabel t q}
  let A := {q | p q ≠ vectorTargetLabel s q}
  let B := {q | p q ≠ vectorTargetLabel t q}
  have hOne : μ Eᶜ = 1 :=
    (measure_of_measure_compl_eq_zero (by simpa using vectorTargetLabel_agreement_null h)).trans
      measure_univ
  have hSub : Eᶜ ⊆ A ∪ B := by
    intro x hx
    by_cases hA : x ∈ A
    · exact Or.inl hA
    · exact Or.inr (fun hB => hx ((not_not.mp hA).symm.trans hB))
  rw [← hOne]
  exact (measure_mono hSub).trans (measure_union_le A B)

private def recordedTarget {n : ℕ} (S : Fin n → Record) : Option Target := by
  classical
  exact if h : ∃ i t, (S i).2 = .inr t then some h.choose_spec.choose else none

private theorem recordedTarget_genuine {n : ℕ} (x : Fin n → Point) (t : Target) :
    recordedTarget (fun i => trainingRecord t (x i)) =
      (if ∃ i, x i = .inr () then some t else none) := by
  classical
  have hTag (i : Fin n) (u : Target)
      (h : (trainingRecord t (x i)).2 = .inr u) : x i = .inr () ∧ u = t := by
    change targetLabel t (x i) = .inr u at h
    cases hx : x i with
    | inl a => rw [hx] at h; exact False.elim (Sum.inl_ne_inr h)
    | inr a =>
      cases a
      rw [hx] at h
      exact ⟨rfl,(Sum.inr.inj h).symm⟩
  by_cases h : ∃ i, x i = .inr ()
  · have he : ∃ i u, (trainingRecord t (x i)).2 = .inr u := by
      obtain ⟨i,hi⟩ := h
      exact ⟨i,t,by simp [trainingRecord,hi,targetLabel]⟩
    unfold recordedTarget
    rw [dif_pos he,if_pos h]
    exact congrArg some (hTag he.choose _ he.choose_spec.choose_spec).2
  · have hn : ¬∃ i u, (trainingRecord t (x i)).2 = .inr u := by
      rintro ⟨i,u,hu⟩
      exact h ⟨i,(hTag i u hu).1⟩
    unfold recordedTarget
    rw [dif_neg hn,if_neg h]

private def prefixChosenTarget {r n : ℕ} (S : Fin r → Fin (n+1) → Record)
    (j : Fin r) : Target := by
  classical
  exact match recordedTarget (S j) with
  | some t => t
  | none =>
    match S j 0 with
    | (.inl x,.inl y) =>
      if h : y ∈ cofullConstantTargets CofullK CofullL ∧ y ∈ observedConstantPrefixes S then
        .inl ⟨y,h.1⟩
      else .inr (y-x)
    | _ => .inr 0

private theorem prefixProductPrediction_as_target {r n : ℕ}
    (S : Fin r → Fin (n+1) → Record) (j : Fin r) :
    prefixProductPrediction S j = targetLabel (prefixChosenTarget S j) := by
  classical
  unfold prefixChosenTarget prefixProductPrediction
  change (match recordedTarget (S j) with
    | some t => targetLabel t
    | none =>
      match S j 0 with
      | (.inl x,.inl y) =>
        if h : y ∈ cofullConstantTargets CofullK CofullL ∧ y ∈ observedConstantPrefixes S then
          targetLabel (.inl ⟨y,h.1⟩)
        else targetLabel (.inr (y-x))
      | _ => targetLabel (.inr 0)) = _
  cases h : recordedTarget (S j) with
  | some t => rfl
  | none =>
    generalize S j 0 = rec
    obtain ⟨p,l⟩ := rec
    cases p with
    | inl x =>
      cases l with
      | inl y =>
        by_cases hy : y ∈ cofullConstantTargets CofullK CofullL ∧ y ∈ observedConstantPrefixes S
        · simp [hy]
        · simp [hy]
      | inr t => rfl
    | inr a => cases l <;> rfl

private theorem const_mem_iff_precedes (t u : ConstantTarget) :
    t.val ∈ constantPrefix u ↔ constantPrecedes t u := by
  constructor
  · rintro ⟨d,hd,h⟩
    have he : d = t := Subtype.ext h
    subst d
    exact hd
  · intro h
    exact ⟨t,h,rfl⟩

/-- The visible finite Boolean pattern of an input array. -/
def observedMarkerPattern {I : Type*} (x : I → Point) : I → Bool := fun i =>
  match x i with
  | .inl _ => false
  | .inr _ => true

theorem observedMarkerPattern_measurable {I : Type*} : Measurable (@observedMarkerPattern I) := by
  apply measurable_pi_iff.mpr
  intro i
  let f : Point → Bool := Sum.elim (fun _ : G => false) (fun _ : Unit => true)
  have hf : Measurable f := measurable_const.sumElim measurable_const
  have he : (fun x : I → Point => observedMarkerPattern x i) =
      (fun x => f (x i)) := by
    funext x
    cases hx : x i <;> simp [f,observedMarkerPattern,hx]
  rw [he]
  exact hf.comp (measurable_pi_apply i)

private theorem observedMarkerPattern_eq_true {I : Type*} (x : I → Point) (i : I) :
    observedMarkerPattern x i = true ↔ x i = .inr () := by
  cases hx : x i with
  | inl u => simp [observedMarkerPattern,hx]
  | inr k => cases k; simp [observedMarkerPattern,hx]

/-- Every constant target lies below an observed constant target. -/
def markerPatternCoversConstants {r n : ℕ} (targets : Fin r → Target)
    (mask : Fin r × Fin n → Bool) : Prop :=
  ∀ j t, targets j = .inl t → ∃ k u, targets k = .inl u ∧
    (∃ i, mask (k,i) = true) ∧ constantPrecedes t u

private theorem observedPrefix_mem_iff {r n : ℕ} (targets : Fin r → Target)
    (x : Fin r × Fin n → Point) (y : G) :
    y ∈ observedConstantPrefixes (trainingColumns targets (fun j i => x (j,i))) ↔
      ∃ k u, targets k = .inl u ∧ (∃ i, x (k,i) = .inr ()) ∧ y ∈ constantPrefix u := by
  classical
  constructor
  · rintro ⟨k,u,he,hy⟩
    change recordedTarget (fun i => trainingRecord (targets k) (x (k,i))) = some (.inl u) at he
    rw [recordedTarget_genuine] at he
    split at he
    · rename_i hm
      exact ⟨k,u,Option.some.inj he,hm,hy⟩
    · cases he
  · rintro ⟨k,u,hk,hm,hy⟩
    refine ⟨k,u,?_,hy⟩
    change recordedTarget (fun i => trainingRecord (targets k) (x (k,i))) = some (.inl u)
    rw [recordedTarget_genuine,if_pos hm,hk]

private def collisionSide (s t : Target) : Set Point :=
  match s,t with
  | .inr a,.inl b => Sum.inl '' ((fun x => x+a) ⁻¹' constantPrefix b)
  | _,_ => ∅

private theorem collisionSide_measurable (s t : Target) : MeasurableSet (collisionSide s t) := by
  cases s with
  | inl u => cases t <;> exact MeasurableSet.empty
  | inr a =>
    cases t with
    | inr b => exact MeasurableSet.empty
    | inl b =>
      have h := (cofullSmall_translate_iff a _).mpr (constantPrefix_small b)
      exact ((fixedMarginalCofullIdeal.measurable_space_iff _).mpr (Or.inl h)).inl_image

private theorem collisionSide_null (s t : Target) : marginal (collisionSide s t) = 0 := by
  cases s with
  | inl u => cases t <;> exact measure_empty
  | inr a =>
    cases t with
    | inr b => exact measure_empty
    | inl b =>
      have h := (cofullSmall_translate_iff a _).mpr (constantPrefix_small b)
      have he := (fixedMarginalCofullIdeal.measurable_space_iff _).mpr (Or.inl h)
      change marginal (Sum.inl '' ((fun x => x+a) ⁻¹' constantPrefix b)) = 0
      rw [marginal_ordinary_image he,(fixedMarginalCofullIdeal.measure_eq_zero_iff _).mpr h,mul_zero]

private def noConstantCollision {r n : ℕ} (targets : Fin r → Target) :
    Set (Fin r × Fin n → Point) :=
  univ.pi (fun i => (⋃ j, collisionSide (targets i.1) (targets j))ᶜ)

private theorem noConstantCollision_full {r n : ℕ} (targets : Fin r → Target) :
    markedProductTrain r n (noConstantCollision targets) = 1 := by
  unfold markedProductTrain noConstantCollision
  rw [Measure.pi_pi]
  have he (i : Fin r × Fin n) :
      marginal (⋃ j, collisionSide (targets i.1) (targets j))ᶜ = 1 :=
    measure_of_measure_compl_eq_zero (by
      rw [compl_compl]
      exact measure_iUnion_null (fun j => collisionSide_null _ _)) |>.trans measure_univ
  exact Finset.prod_eq_one (fun i _ => he i)

private theorem prefixChosenTarget_success {r n : ℕ} (targets : Fin r → Target)
    (x : Fin r × Fin (n+1) → Point) (hGood : x ∈ noConstantCollision targets) :
    ((fun j => prefixChosenTarget (trainingColumns targets (fun j i => x (j,i))) j) = targets) ↔
      markerPatternCoversConstants targets (observedMarkerPattern x) := by
  classical
  let S := trainingColumns targets (fun j i => x (j,i))
  have hAt (j : Fin r) : recordedTarget (S j) =
      if ∃ i, x (j,i) = .inr () then some (targets j) else none :=
    recordedTarget_genuine (fun i => x (j,i)) (targets j)
  have hObserved (y : G) := observedPrefix_mem_iff targets x y
  have hMem (t : ConstantTarget) :
      t.val ∈ observedConstantPrefixes S ↔
        ∃ j u, targets j = .inl u ∧ (∃ i, observedMarkerPattern x (j,i) = true) ∧
          constantPrecedes t u := by
    rw [hObserved]
    simp only [observedMarkerPattern_eq_true,const_mem_iff_precedes]
  have hCoord (j : Fin r) :
      prefixChosenTarget S j = targets j ↔
        ∀ t, targets j = .inl t → t.val ∈ observedConstantPrefixes S := by
    by_cases hM : ∃ i, x (j,i) = .inr ()
    · unfold prefixChosenTarget
      rw [hAt,if_pos hM]
      exact ⟨fun _ t he => (hObserved t.val).mpr ⟨j,t,he,hM,(const_mem_iff_precedes t t).mpr le_rfl⟩,
        fun _ => rfl⟩
    · unfold prefixChosenTarget
      rw [hAt,if_neg hM]
      have hFirst : ∃ u, x (j,0) = .inl u := by
        cases hx : x (j,0) with
        | inl u => exact ⟨u,rfl⟩
        | inr a => cases a; exact False.elim (hM ⟨0,hx⟩)
      obtain ⟨u,hu⟩ := hFirst
      have hS : S j 0 = (.inl u,.inl (ordinaryLabel (targets j) u)) := by
        simp [S,trainingColumns,trainingRecord,targetLabel,hu]
      rw [hS]
      cases hT : targets j with
      | inl t =>
        by_cases hb : t.val ∈ observedConstantPrefixes S
        · have he : t.val ∈ cofullConstantTargets CofullK CofullL ∧
              t.val ∈ observedConstantPrefixes S := ⟨t.property,hb⟩
          simp only [ordinaryLabel,dif_pos he,Sum.inl.injEq]
          exact ⟨fun _ v hv => hv ▸ hb,fun _ => True.intro⟩
        · have he : ¬(t.val ∈ cofullConstantTargets CofullK CofullL ∧
              t.val ∈ observedConstantPrefixes S) := fun h => hb h.2
          simp only [ordinaryLabel,dif_neg he,Sum.inr_ne_inl,false_iff]
          exact fun h => hb (h t rfl)
      | inr a =>
        have hAvoid : u+a ∉ observedConstantPrefixes S := by
          intro hy
          obtain ⟨k,t,ht,_,hp⟩ := (hObserved (u+a)).mp hy
          have h := hGood (j,0) (mem_univ _) 
          change x (j,0) ∉ ⋃ k, collisionSide (targets j) (targets k) at h
          apply h
          refine mem_iUnion.mpr ⟨k,?_⟩
          rw [hu,hT,ht]
          exact ⟨u,hp,rfl⟩
        have he : ¬(u+a ∈ cofullConstantTargets CofullK CofullL ∧
            u+a ∈ observedConstantPrefixes S) := fun h => hAvoid h.2
        simp only [ordinaryLabel,dif_neg he,Sum.inr.injEq]
        rw [add_comm u a,add_sub_cancel_right]
        exact ⟨fun _ _ h => False.elim (Sum.inr_ne_inl h),fun _ => rfl⟩
  exact ⟨fun h j t hj => (hMem t).mp ((hCoord j).mp (congrFun h j) t hj),
    fun h => funext (fun j => (hCoord j).mpr (fun t ht => (hMem t).mpr (h j t ht)))⟩

/-- The actual prefix learner's whole-vector test error is determined
almost everywhere by its finite marker pattern. -/
theorem prefixProductTestError_ae_markerPattern {r n : ℕ} (targets : Fin r → Target) :
    prefixProductTestError (n := n) targets =ᵐ[markedProductTrain r (n+1)]
      fun x => if markerPatternCoversConstants targets (observedMarkerPattern x) then 0 else 1 := by
  classical
  let μ := markedProductTrain r (n+1)
  have hMeas : MeasurableSet (noConstantCollision (n := n+1) targets) :=
    MeasurableSet.univ_pi (fun i => (MeasurableSet.iUnion (fun j =>
      collisionSide_measurable (targets i.1) (targets j))).compl)
  have hFull : ∀ᵐ x ∂μ, x ∈ noConstantCollision targets :=
    (mem_ae_iff_prob_eq_one hMeas).mpr (noConstantCollision_full targets)
  filter_upwards [hFull] with x hx
  let S := trainingColumns targets (fun j i => x (j,i))
  have hPred : prefixProductTestError targets x =
      vectorTestError (vectorTargetLabel (fun j => prefixChosenTarget S j)) targets := by
    unfold prefixProductTestError vectorTestError vectorTargetLabel
    simp_rw [prefixProductPrediction_as_target]
    rfl
  rw [hPred,vectorTestError_of_target]
  by_cases h : markerPatternCoversConstants targets (observedMarkerPattern x)
  · rw [if_pos h,if_pos ((prefixChosenTarget_success targets x hx).mpr h)]
  · rw [if_neg h,if_neg (fun he => h ((prefixChosenTarget_success targets x hx).mp he))]

/-- Targetwise completed measurability of the actual product test loss. -/
theorem prefixProductTestError_aemeasurable {r n : ℕ} (targets : Fin r → Target) :
    AEMeasurable (prefixProductTestError (n := n) targets) (markedProductTrain r (n+1)) := by
  classical
  have hm : Measurable (fun mask : Fin r × Fin (n+1) → Bool =>
      if markerPatternCoversConstants targets mask then (0 : ℝ≥0∞) else 1) :=
    measurable_of_countable _
  exact ((hm.comp observedMarkerPattern_measurable).aemeasurable).congr
    (prefixProductTestError_ae_markerPattern targets).symm

end

end LeanPapers.DirectSums.Risk.CofullMarker
