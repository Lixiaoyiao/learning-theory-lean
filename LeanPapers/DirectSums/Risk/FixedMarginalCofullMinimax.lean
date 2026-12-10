import LeanPapers.DirectSums.Risk.FixedMarginalCofullMarker
import Mathlib.Tactic.Linarith

/-! The exact single-task minimax risk on the marked input marginal. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option maxHeartbeats 650000

local instance : MeasurableSpace G := fixedMarginalCofullIdeal.space
local instance : MeasurableSpace Target := ⊤

private def liftOrdinarySample {n : ℕ} (z : Fin n → G) : Fin n → Point :=
  fun i => Sum.inl (z i)

private theorem liftOrdinarySample_measurable (n : ℕ) :
    Measurable (liftOrdinarySample (n := n)) :=
  measurable_pi_iff.mpr (fun i => measurable_inl.comp (measurable_pi_apply i))

private theorem ordinarySide_measurable : MeasurableSet (Set.range (Sum.inl : G → Point)) := by
  rw [← Set.image_univ]
  exact MeasurableSet.univ.inl_image

private theorem marginal_restrict_ordinary :
    marginal.restrict (Set.range (Sum.inl : G → Point)) =
      (1/2 : ℝ≥0∞) • Measure.map Sum.inl fixedMarginalCofullIdeal.measure := by
  ext s hs
  unfold marginal
  rw [Measure.restrict_apply hs,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.map_apply measurable_inl (hs.inter ordinarySide_measurable),
    Measure.map_apply measurable_inl hs,Measure.dirac_apply' _ (hs.inter ordinarySide_measurable)]
  have hP : (Sum.inl : G → Point) ⁻¹' Set.range Sum.inl = univ := by
    ext a
    simp
  have hM : (Sum.inr () : Point) ∉ s ∩ Set.range Sum.inl := by
    simp
  rw [preimage_inter,hP,inter_univ,indicator_of_notMem hM]
  simp

/-- Restricting the marked iid law to samples without a marker gives a
scaled copy of the ordinary iid law. -/
theorem marked_train_restrict_markerFree (n : ℕ) :
    (Measure.pi (fun _ : Fin n => marginal)).restrict (markerFree n) =
      (1/2 : ℝ≥0∞)^n •
        Measure.map liftOrdinarySample (fixedMarginalCofullIdeal.productMeasure (Fin n)) := by
  rw [markerFree,Measure.restrict_pi_pi]
  simp_rw [marginal_restrict_ordinary]
  unfold CofullIdeal.productMeasure liftOrdinarySample
  rw [Measure.pi_map_pi (fun _ => measurable_inl.aemeasurable)]
  letI : IsFiniteMeasure ((1/2 : ℝ≥0∞) •
      Measure.map (Sum.inl : G → Point) fixedMarginalCofullIdeal.measure) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply measurable_inl MeasurableSet.univ,
      preimage_univ,measure_univ,mul_one]
    norm_num
  refine Measure.pi_eq (fun s _ => ?_)
  rw [Measure.smul_apply,Measure.pi_pi,smul_eq_mul]
  simp_rw [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  simp

private theorem ordinaryTrain_map_ac (n : ℕ) :
    Measure.map liftOrdinarySample (fixedMarginalCofullIdeal.productMeasure (Fin n)) ≪
      Measure.pi (fun _ : Fin n => marginal) := by
  intro s hs
  have hle := Measure.le_iff'.mp (Measure.restrict_le_self (s := markerFree n)
    (μ := Measure.pi (fun _ : Fin n => marginal))) s
  have hzero : ((Measure.pi (fun _ : Fin n => marginal)).restrict (markerFree n)) s = 0 :=
    le_antisymm (hle.trans_eq hs) bot_le
  rw [marked_train_restrict_markerFree,Measure.smul_apply,smul_eq_mul] at hzero
  have hq : (1/2 : ℝ≥0∞)^n ≠ 0 := pow_ne_zero _ (ENNReal.div_ne_zero.mpr ⟨one_ne_zero,by simp⟩)
  exact (mul_eq_zero.mp hzero).resolve_left hq

/-- Actual test error at a fixed training transcript. -/
def markedTestLoss {n : ℕ} (A : (Fin n → Record) → Point → Label)
    (t : Target) (x : Fin n → Point) : ℝ :=
  (marginal {q | A (fun i => trainingRecord t (x i)) q ≠ targetLabel t q}).toReal

/-- Targetwise admissibility for the iterated training risk. -/
def MarkedAdmissible {n : ℕ} (A : (Fin n → Record) → Point → Label) : Prop :=
  ∀ t, AEMeasurable (markedTestLoss A t) (Measure.pi (fun _ : Fin n => marginal))

/-- Expected test risk of a deterministic rule on the marked iid law. -/
def markedExpectedRisk {n : ℕ} (A : (Fin n → Record) → Point → Label) (t : Target) : ℝ :=
  ∫ x, markedTestLoss A t x ∂Measure.pi (fun _ : Fin n => marginal)

private theorem markedTestLoss_nonneg {n : ℕ} (A : (Fin n → Record) → Point → Label)
    (t : Target) (x : Fin n → Point) : 0 ≤ markedTestLoss A t x :=
  ENNReal.toReal_nonneg

private theorem markedTestLoss_le_one {n : ℕ} (A : (Fin n → Record) → Point → Label)
    (t : Target) (x : Fin n → Point) : markedTestLoss A t x ≤ 1 := by
  unfold markedTestLoss
  simpa using ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top prob_le_one

private theorem markedConditional_measurable {n : ℕ} {A : (Fin n → Record) → Point → Label}
    (hA : MarkedAdmissible A) (t : Target) :
    AEMeasurable (fun z => markedTestLoss A t (liftOrdinarySample z))
      (fixedMarginalCofullIdeal.productMeasure (Fin n)) :=
  ((hA t).mono_ac (ordinaryTrain_map_ac n)).comp_measurable (liftOrdinarySample_measurable n)

private theorem markedConditional_integral_le {n : ℕ}
    {A : (Fin n → Record) → Point → Label} (hA : MarkedAdmissible A) (t : Target) :
    (1/2 : ℝ)^n * (∫ z, markedTestLoss A t (liftOrdinarySample z)
                       ∂fixedMarginalCofullIdeal.productMeasure (Fin n)) ≤ markedExpectedRisk A t := by
  have hMap : AEMeasurable (markedTestLoss A t)
      (Measure.map liftOrdinarySample (fixedMarginalCofullIdeal.productMeasure (Fin n))) :=
    (hA t).mono_ac (ordinaryTrain_map_ac n)
  have hInt : Integrable (markedTestLoss A t) (Measure.pi (fun _ : Fin n => marginal)) := by
    refine (integrable_const (1:ℝ)).mono' (hA t).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (markedTestLoss_nonneg A t x)]
      exact markedTestLoss_le_one A t x)
  have h := integral_mono_measure (Measure.restrict_le_self (s := markerFree n))
      (Filter.Eventually.of_forall (markedTestLoss_nonneg A t)) hInt
  rw [marked_train_restrict_markerFree,integral_smul_measure,integral_map
    (liftOrdinarySample_measurable n).aemeasurable hMap.aestronglyMeasurable] at h
  simpa [markedExpectedRisk,smul_eq_mul,ENNReal.toReal_pow,ENNReal.toReal_div] using h

private theorem constant_translation_marked_test_compare
    (p : Point → Label) (t : cofullConstantTargets CofullK CofullL) (s : G) :
    (1 : ℝ) ≤ (marginal {q | p q ≠ targetLabel (.inl t) q}).toReal +
      (marginal {q | p q ≠ targetLabel (.inr s) q}).toReal := by
  let A := {q | p q ≠ targetLabel (.inl t) q}
  let B := {q | p q ≠ targetLabel (.inr s) q}
  let W : Set Point := Sum.inl '' ({t.val-s} : Set G)
  have hSmall : fixedMarginalCofullIdeal.null ({t.val-s} : Set G) := cofullSmall_singleton _
  have hm : MeasurableSet ({t.val-s} : Set G) :=
    (fixedMarginalCofullIdeal.measurable_space_iff _).mpr (Or.inl hSmall)
  have h0 : marginal W = 0 := by
    change marginal (Sum.inl '' ({t.val-s} : Set G)) = 0
    rw [marginal_ordinary_image hm,(fixedMarginalCofullIdeal.measure_eq_zero_iff _).mpr hSmall,
      mul_zero]
  have h1 : marginal Wᶜ = 1 := measure_of_measure_compl_eq_zero (by simpa using h0) |>.trans
    measure_univ
  have hs : Wᶜ ⊆ A ∪ B := by
    intro q hq
    by_cases hqA : q ∈ A
    · exact Or.inl hqA
    · refine Or.inr (fun hqB => hq ?_)
      have he : targetLabel (.inl t) q = targetLabel (.inr s) q :=
        (not_not.mp hqA).symm.trans hqB
      cases q with
      | inl x =>
        have ht : t.val = x+s := Sum.inl.inj he
        refine ⟨t.val-s,mem_singleton _,congrArg Sum.inl ?_⟩
        rw [ht,add_sub_cancel_right]
      | inr u => exact False.elim (Sum.inl_ne_inr (Sum.inr.inj he))
  have h := (measure_mono (μ := marginal) hs).trans (measure_union_le A B)
  rw [h1] at h
  have hA : marginal A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hB : marginal B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)).mpr h
  rw [ENNReal.toReal_one,ENNReal.toReal_add hA hB] at hReal
  exact hReal

/-- Every admissible deterministic rule has a marked target with risk at
least (2^{-n-1}). -/
theorem markedDeterministicRisk_lower {n : ℕ}
    (A : (Fin n → Record) → Point → Label) (hA : MarkedAdmissible A) :
    ∃ t, (1/2 : ℝ)^n * (1/2) ≤ markedExpectedRisk A t := by
  let C (t : cofullConstantTargets CofullK CofullL) (z : Fin n → G) :=
    markedTestLoss A (.inl t) (liftOrdinarySample z)
  let R (s : G) (z : Fin n → G) := markedTestLoss A (.inr s) (liftOrdinarySample z)
  have hKlo : Cardinal.aleph0 < Cardinal.mk CofullK :=
    Cardinal.aleph0_lt_aleph_one.trans_eq cofullK_card.symm
  have hComp (t : cofullConstantTargets CofullK CofullL) (s x : G)
      (h : x+s = t.val) : 1 ≤ C t (fun _ => x) + R s (fun _ => x) := by
    have hSame : (fun _ : Fin n => trainingRecord (Sum.inl t) (Sum.inl x)) =
        (fun _ : Fin n => trainingRecord (Sum.inr s) (Sum.inl x)) := by
      funext _
      change (Sum.inl x,Sum.inl t.val) = (Sum.inl x,Sum.inl (x+s))
      rw [h]
    unfold C R markedTestLoss liftOrdinarySample
    rw [hSame]
    exact constant_translation_marked_test_compare _ t s
  rcases fixedMarginal_cofull_conditional_loss hKlo cofullK_card.le cofullL_large C R
    (fun t => markedConditional_measurable hA (.inl t))
    (fun s => markedConditional_measurable hA (.inr s)) hComp with ⟨t,ht⟩ | ⟨s,hs⟩
  · exact ⟨.inl t,(mul_le_mul_of_nonneg_left ht (by positivity)).trans
      (markedConditional_integral_le hA (.inl t))⟩
  · exact ⟨.inr s,(mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (markedConditional_integral_le hA (.inr s))⟩

private theorem singlePrediction_admissible (n : ℕ) : MarkedAdmissible (singlePrediction (n := n)) := by
  classical
  intro t
  have hEq : markedTestLoss singlePrediction t =
      (markerFree (n+1)).indicator (fun _ => (1/2 : ℝ)) := by
    funext x
    by_cases hx : x ∈ markerFree (n+1)
    · obtain ⟨u,_,he⟩ := singlePrediction_of_markerFree t hx
      unfold markedTestLoss
      rw [he,guessFromOrdinary_error,indicator_of_mem hx,ENNReal.toReal_div]
      norm_num
    · have hm : ∃ i, x i = .inr () := by
        by_contra! hm
        apply hx
        intro i _
        cases he : x i with
        | inl u => exact ⟨u,rfl⟩
        | inr y => cases y; exact False.elim (hm i he)
      unfold markedTestLoss
      rw [singlePrediction_of_marker t hm,indicator_of_notMem hx]
      simp
  rw [hEq]
  exact (measurable_const.indicator (markerFree_measurable _)).aemeasurable

/-- Deterministic minimax risk as the infimum of uniform target bounds
achieved by admissible rules. -/
def markedDeterministicMinimax (n : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ A : (Fin n → Record) → Point → Label,
    MarkedAdmissible A ∧ ∀ t, markedExpectedRisk A t ≤ e}

/-- Exact deterministic single-task minimax risk on the actual marked
training and test model, for every positive sample size. -/
theorem markedDeterministicMinimax_exact (n : ℕ) :
    markedDeterministicMinimax (n+1) = (1/2 : ℝ)^(n+1) * (1/2) := by
  let S : Set ℝ := {e | ∃ A : (Fin (n+1) → Record) → Point → Label,
    MarkedAdmissible A ∧ ∀ t, markedExpectedRisk A t ≤ e}
  let c : ℝ := (1/2)^(n+1)*(1/2)
  have hmin : ∀ e ∈ S, c ≤ e := by
    rintro e ⟨A,hA,he⟩
    obtain ⟨t,ht⟩ := markedDeterministicRisk_lower A hA
    exact ht.trans (he t)
  have hmem : c ∈ S := by
    refine ⟨singlePrediction,singlePrediction_admissible n,fun t => ?_⟩
    exact (singlePrediction_expected_error t).le
  exact le_antisymm (csInf_le ⟨c,hmin⟩ hmem) (le_csInf ⟨c,hmem⟩ hmin)

end

end LeanPapers.DirectSums.Risk.CofullMarker
