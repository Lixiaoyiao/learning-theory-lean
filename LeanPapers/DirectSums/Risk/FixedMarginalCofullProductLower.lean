import LeanPapers.DirectSums.Risk.FixedMarginalCofullProductMeasurable
import LeanPapers.DirectSums.Risk.FixedMarginalCofullMaskLaw
import Mathlib.Tactic.Linarith

/-! The integrated fixed-marginal product lower bound. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory Filter Classical
open scoped ENNReal BigOperators

noncomputable section

set_option maxHeartbeats 1000000

local instance measurableSpaceFixedMarginalCofullProductLower : MeasurableSpace G := fixedMarginalCofullIdeal.space

/-- The first task has no marker in this pattern. -/
def firstTaskUnmarked {r n : ℕ} (m : Fin (r+1) × Fin n → Bool) : Prop :=
  ∀ i, m (0,i) = false

private def firstRowOrdinary (r n : ℕ) : Set (Fin (r+1) × Fin n → Point) :=
  univ.pi (fun i => if i.1 = 0 then Set.range Sum.inl else univ)

private theorem firstRowOrdinary_measurable (r n : ℕ) : MeasurableSet (firstRowOrdinary r n) := by
  apply MeasurableSet.univ_pi
  intro i
  split
  · rw [← image_univ]
    exact MeasurableSet.univ.inl_image
  · exact MeasurableSet.univ

private theorem firstRowOrdinary_mass (r n : ℕ) :
    markedProductTrain (r+1) n (firstRowOrdinary r n) = (1/2 : ℝ≥0∞)^n := by
  have hOrd : marginal (Set.range Sum.inl) = 1/2 := by
    rw [← image_univ,marginal_ordinary_image MeasurableSet.univ]
    simp
  unfold markedProductTrain firstRowOrdinary
  rw [Measure.pi_pi,Fintype.prod_prod_type]
  have he (i : Fin (r+1)) : (∏ _ : Fin n,
      marginal (if i = 0 then Set.range Sum.inl else univ)) =
      if i = 0 then (1/2 : ℝ≥0∞)^n else 1 := by
    by_cases hi : i = 0 <;> simp [hi,hOrd]
  simp [he]

private theorem fillIndexedMarkers_firstRowOrdinary {r n : ℕ}
    (m : Fin (r+1) × Fin n → Bool) (z : Fin (r+1) × Fin n → G) :
    fillIndexedMarkers m z ∈ firstRowOrdinary r n ↔ firstTaskUnmarked m := by
  constructor
  · intro h i
    have he := h (0,i) (mem_univ _)
    change fillIndexedMarkers m z (0,i) ∈ (if (0 : Fin (r+1)) = 0 then Set.range Sum.inl else univ)
      at he
    cases hm : m (0,i)
    · rfl
    · simp [fillIndexedMarkers,hm] at he
  · intro h j _
    change fillIndexedMarkers m z j ∈ (if j.1 = 0 then Set.range Sum.inl else univ)
    by_cases hi : j.1 = 0
    · have he : j = (0,j.2) := Prod.ext hi rfl
      rw [if_pos hi,he]
      simp [fillIndexedMarkers,h j.2]
    · simp [hi]

private def firstOrdinaryIndicator {r n : ℕ} : (Fin (r+1) × Fin n → Point) → ℝ :=
  (firstRowOrdinary r n).indicator (fun _ => 1)

private theorem firstOrdinaryIndicator_integrable (r n : ℕ) :
    Integrable (firstOrdinaryIndicator (r := r) (n := n)) (markedProductTrain (r+1) n) :=
  (integrable_const _).indicator (firstRowOrdinary_measurable r n)

private theorem firstOrdinaryIndicator_integral (r n : ℕ) :
    ∫ x, firstOrdinaryIndicator x ∂markedProductTrain (r+1) n = (1/2 : ℝ)^n := by
  unfold firstOrdinaryIndicator
  rw [integral_indicator (firstRowOrdinary_measurable r n),integral_const,Measure.real,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,firstRowOrdinary_mass,
    ENNReal.toReal_pow,ENNReal.toReal_div]
  norm_num

private theorem firstOrdinaryIndicator_conditional {r n : ℕ} (m : Fin (r+1) × Fin n → Bool) :
    ∫ z, firstOrdinaryIndicator (fillIndexedMarkers m z)
      ∂fixedMarginalCofullIdeal.productMeasure (Fin (r+1) × Fin n) =
      if firstTaskUnmarked m then 1 else 0 := by
  by_cases hm : firstTaskUnmarked m
  · simp [firstOrdinaryIndicator,indicator_of_mem ((fillIndexedMarkers_firstRowOrdinary m _).mpr hm),hm]
  · simp [firstOrdinaryIndicator,indicator_of_notMem (fun h => hm
        ((fillIndexedMarkers_firstRowOrdinary m _).mp h)),hm]

private def changeFirst {r : ℕ} (base : Fin (r+1) → Target) (t : Target) : Fin (r+1) → Target :=
  Function.update base 0 t

/-- Integrated product comparison. The pointwise premise is exactly
what follows for both deterministic and shared-seed randomized rules:
distinct targets with the same transcript have total test loss at
least one. -/
theorem markedProduct_comparison_lower {r n : ℕ}
    (L : (Fin (r+1) → Target) → (Fin (r+1) × Fin n → Point) → ℝ)
    (hM : ∀ targets, AEMeasurable (L targets) (markedProductTrain (r+1) n))
    (hB : ∀ targets x, 0 ≤ L targets x ∧ L targets x ≤ 1)
    (hComp : ∀ a b x, a ≠ b →
      trainingColumns a (fun j i => x (j,i)) = trainingColumns b (fun j i => x (j,i)) →
      1 ≤ L a x + L b x) :
    ∃ t, (1/2 : ℝ)^n * (1/2) ≤ ∫ x, L t x ∂markedProductTrain (r+1) n := by
  classical
  let I := Fin (r+1) × Fin n
  let Mask := I → Bool
  let μ := fixedMarginalCofullIdeal.productMeasure I
  let base : Fin (r+1) → Target := fun _ => .inr 0
  let left (t : ConstantTarget) := changeFirst base (.inl t)
  let right (s : G) := changeFirst base (.inr s)
  have hMeas (t : Fin (r+1) → Target) (m : Mask) :
      AEMeasurable (fun z => L t (fillIndexedMarkers m z)) μ :=
    ((hM t).mono_ac (filledPattern_ac I m)).comp_measurable (fillIndexedMarkers_measurable m)
  choose U rectL hLnull hLval hLae using fun t m =>
    fixedMarginalCofullIdeal.const_real_on_full_rectangle (hMeas (left t) m)
  choose V rectR hRnull hRval hRae using fun s m =>
    fixedMarginalCofullIdeal.const_real_on_full_rectangle (hMeas (right s) m)
  let Q (t : ConstantTarget) := ⋂ a : Mask × Fin n, rectL t a.1 (0,a.2)
  let P (s : G) := ⋂ a : Mask × Fin n, rectR s a.1 (0,a.2)
  have hInter {A : Type} [Countable A] (S : A → Set G)
      (hS : ∀ i, fixedMarginalCofullIdeal.null (S i)ᶜ) :
      CofullSmall (⋂ i, S i)ᶜ := by
    change fixedMarginalCofullIdeal.null (⋂ i, S i)ᶜ
    apply (fixedMarginalCofullIdeal.measure_eq_zero_iff _).mp
    rw [compl_iInter]
    exact measure_iUnion_null (fun i => (fixedMarginalCofullIdeal.measure_eq_zero_iff _).mpr (hS i))
  obtain ⟨t,s,x,hQ,hP,hx⟩ :=
    exists_cofull_same_transcript
      (Cardinal.aleph0_lt_aleph_one.trans_eq cofullK_card.symm)
      cofullK_card.le cofullL_large Q P (fun t => hInter _ (fun i => hLnull t i.1 _))
      (fun s => hInter _ (fun i => hRnull s i.1 _))
  have hSameRisk (m : Mask) (hm : firstTaskUnmarked m) : 1 ≤ U t m + V s m := by
    have hBoth (i : I) : (rectL t m i ∩ rectR s m i).Nonempty := by
      by_contra! h
      have he : fixedMarginalCofullIdeal.null (rectL t m i ∩ rectR s m i)ᶜ := by
        rw [compl_inter]
        exact fixedMarginalCofullIdeal.union_mem (hLnull t m i) (hRnull s m i)
      apply fixedMarginalCofullIdeal.univ_not_mem
      simpa only [h,compl_empty] using he
    choose y hy using hBoth
    let z (i : I) := if i.1 = 0 then x else y i
    have hZ (i : I) : z i ∈ rectL t m i ∩ rectR s m i := by
      by_cases he : i.1 = 0
      · have hi : i = (0,i.2) := Prod.ext he rfl
        rw [hi]
        have hq := mem_iInter.mp hQ (m,i.2)
        have hp := mem_iInter.mp hP (m,i.2)
        simpa [z] using And.intro hq hp
      · simpa [z,he] using hy i
    have ht : left t ≠ right s := fun he => by
      have hAt := congrFun he 0
      simp [left,right,changeFirst] at hAt
    let w := fillIndexedMarkers m z
    have hS : trainingColumns (left t) (fun j i => w (j,i)) =
        trainingColumns (right s) (fun j i => w (j,i)) := by
      funext j i
      by_cases hj : j = 0
      · subst j
        have hw : w (0,i) = .inl x := by simp [w,fillIndexedMarkers,z,hm i]
        simp [trainingColumns,trainingRecord,left,right,changeFirst,hw,targetLabel,ordinaryLabel,hx]
      · simp [trainingColumns,left,right,changeFirst,Function.update_of_ne hj]
    have hComp' := hComp (left t) (right s) w ht hS
    rw [hLval t m z (fun i _ => (hZ i).1),hRval s m z (fun i _ => (hZ i).2)] at hComp'
    exact hComp'
  have hU (m : Mask) : ∫ z, L (left t) (fillIndexedMarkers m z) ∂μ = U t m := by
    rw [integral_congr_ae (hLae t m)]
    simp
  have hV (m : Mask) : ∫ z, L (right s) (fillIndexedMarkers m z) ∂μ = V s m := by
    rw [integral_congr_ae (hRae s m)]
    simp
  have hInt (a : Fin (r+1) → Target) : Integrable (L a) (markedProductTrain (r+1) n) := by
    refine (integrable_const (1:ℝ)).mono' (hM a).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (hB a x).1]; exact (hB a x).2)
  have hSum :
      (1/2 : ℝ)^n ≤ (∫ w, L (left t) w ∂markedProductTrain (r+1) n) +
      (∫ w, L (right s) w ∂markedProductTrain (r+1) n) := by
    have hCond (m : Mask) :
        (∫ z, firstOrdinaryIndicator (fillIndexedMarkers m z) ∂μ) ≤
          (∫ z, L (left t) (fillIndexedMarkers m z) ∂μ) +
          (∫ z, L (right s) (fillIndexedMarkers m z) ∂μ) := by
      rw [firstOrdinaryIndicator_conditional,hU,hV]
      by_cases hm : firstTaskUnmarked m
      · simpa [hm] using hSameRisk m hm
      · have hUL : 0 ≤ U t m := (hU m) ▸ integral_nonneg (fun _ => (hB (left t) _).1)
        have hVR : 0 ≤ V s m := (hV m) ▸ integral_nonneg (fun _ => (hB (right s) _).1)
        simpa [hm] using add_nonneg hUL hVR
    have he := marked_integral_pattern_compare (I := I) (hInt (left t)) (hInt (right s))
      (firstOrdinaryIndicator_integrable r n) hCond
    change (∫ x, firstOrdinaryIndicator x ∂markedProductTrain (r+1) n) ≤ _ at he
    rw [firstOrdinaryIndicator_integral] at he
    exact he
  by_cases h : (1/2 : ℝ)^n * (1/2) ≤ ∫ w, L (left t) w ∂markedProductTrain (r+1) n
  · exact ⟨left t,h⟩
  · exact ⟨right s,by linarith⟩

/-- A deterministic product rule sees the full array of labeled
training examples and predicts a test label vector. -/
abbrev MarkedProductLearner (r n : ℕ) :=
  (Fin r → Fin n → Record) → (Fin r → Point) → Fin r → Label

/-- Scalar whole-vector test error of an arbitrary product rule. -/
def markedProductTestLoss {r n : ℕ} (A : MarkedProductLearner r n) (targets : Fin r → Target)
    (x : Fin r × Fin n → Point) : ℝ :=
  (vectorTestError (A (trainingColumns targets (fun j i => x (j,i)))) targets).toReal

/-- Every admissible deterministic product rule has worst-target
expected error at least (2^{-n-1}). -/
theorem markedProductDeterministicRisk_lower {r n : ℕ}
    (A : MarkedProductLearner (r+1) n)
    (hM : ∀ targets, AEMeasurable (markedProductTestLoss A targets) (markedProductTrain (r+1) n)) :
    ∃ t, (1/2 : ℝ)^n * (1/2) ≤
      ∫ x, markedProductTestLoss A t x ∂markedProductTrain (r+1) n := by
  apply markedProduct_comparison_lower _ hM
  · intro t x
    exact ⟨ENNReal.toReal_nonneg,by
      unfold markedProductTestLoss
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  · intro a b x hne he
    unfold markedProductTestLoss
    rw [he]
    let p := A (trainingColumns b (fun j i => x (j,i)))
    have hh := vectorTestError_pair_ge_one p hne
    have hA : vectorTestError p a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have hB : vectorTestError p b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have h := (ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)).mpr hh
    rw [ENNReal.toReal_add hA hB,ENNReal.toReal_one] at h
    exact h

end

end LeanPapers.DirectSums.Risk.CofullMarker
