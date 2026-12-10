import LeanPapers.DirectSums.Risk.AtomicIIDMajority
import LeanPapers.DirectSums.Risk.FinitePriorFeasibility
import LeanPapers.DirectSums.Risk.StandardBorelRandomizedCH

/-! Glue atomic and diffuse training branches for the deterministic
part of the standard Borel CH implication. -/

open Set MeasureTheory Filter
open scoped Cardinal ENNReal Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

private theorem threshold_error_le_two {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (correct : Z → Prop) (score : Z → ℝ≥0∞)
    (hM : Measurable score) (hOne : ∀ᵐ z ∂μ, score z ≤ 1)
    (hGood : ∀ᵐ z ∂μ, (1/2 : ℝ) < (score z).toReal → correct z) :
    (∫⁻ z, (if correct z then 0 else 1 : ℝ≥0∞) ∂μ) ≤ 2*(1-∫⁻ z, score z ∂μ) := by
  classical
  have hScoreInt : (∫⁻ z, score z ∂μ) ≠ ∞ := by
    have h : (∫⁻ z, score z ∂μ) ≤ ∫⁻ _ : Z, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae hOne
    rw [lintegral_const,measure_univ,mul_one] at h
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  calc
    _ ≤ ∫⁻ z, 2*(1-score z) ∂μ := lintegral_mono_ae (by
      filter_upwards [hOne,hGood] with z hz hG
      by_cases hs : correct z
      · rw [if_pos hs]
        exact zero_le _
      · rw [if_neg hs]
        have hReal : (score z).toReal ≤ 1/2 := le_of_not_gt (fun h => hs (hG h))
        have hF : score z ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hz
        have hHalf : score z ≤ (1/2 : ℝ≥0∞) :=
          (ENNReal.toReal_le_toReal hF (by simp)).mp (by simpa only
            [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using hReal)
        calc
          1 = 2*(1-(1/2 : ℝ≥0∞)) := by
            rw [ENNReal.sub_half ENNReal.one_ne_top,two_mul,ENNReal.add_halves]
          _ ≤ _ := mul_le_mul_right (tsub_le_tsub_left hHalf 1) 2)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by simp),lintegral_sub' hM.aemeasurable hScoreInt hOne,
        lintegral_const,measure_univ,mul_one]

open PrefixAllocation

/-- For every iid marginal, countable-prefix success scores give an
admissible deterministic predictor attaining the two-times risk bound.
The fixed target condition is used in the countability of the atomic
training transcripts and in the null fallback event on the diffuse branch. -/
theorem iid_exists_targetwise_majority_mixed {I X Y : Type*}
    [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableEq Y]
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ)
    (h : I → X → Y) (hM : ∀ i, Measurable (h i)) (hPrefix : ∀ i : I, Countable (Iic i))
    (e : X → Y) (he : Measurable e) (heInj : Function.Injective e) (default : Y)
    {a : ℝ} (ha : a < sInf (FinitePrior.finitePriorValues
      (Measure.pi (fun _ : Fin (n+1) => D)) (FinitePrior.trainingPath h) (FinitePrior.testPath h))) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    ∃ predict : (Fin n → Y) → (Fin (n+1) → X) → Y, ∀ i : I,
      AEMeasurable (fun z => if predict (FinitePrior.trainingPath h z i) z = h i (z 0)
        then (1 : ℝ≥0∞) else 0) μ ∧
      (∫⁻ z, (if predict (FinitePrior.trainingPath h z i) z = h i (z 0)
        then (0 : ℝ≥0∞) else 1) ∂μ) ≤ 2*(1-ENNReal.ofReal a) := by
  classical
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  let train (i : I) (z : Fin (n+1) → X) := FinitePrior.trainingPath h z i
  let lab (i : I) (z : Fin (n+1) → X) := FinitePrior.testPath h z i
  have heq (i j : I) : MeasurableSet {x | h i x = h j x} :=
    measurableSet_eq_fun (hM i) (hM j)
  obtain ⟨hT,hL⟩ := FinitePrior.iid_measurable_agreement (n := n) h heq
  have hFinite := finite_prior_threshold_feasible μ train lab hT hL ha
  obtain ⟨w,hW,hOne,hLevel,hI⟩ :=
    exists_targetwise_prefix_density μ train lab hT hL hPrefix (fun _ => ENNReal.ofReal a) hFinite
  have hPath : TargetIntervalOnIID D h w := fun i =>
    (hI i).mono (fun _ ⟨j,_,hj,_,hlen⟩ => ⟨j,hj,hlen⟩)
  obtain ⟨atomicPredict,hAtomMeas,hAtomGood⟩ :=
    exists_atomicIID_majority D h hM w hW hPath default
  let fallback (_ : Fin n → Y) (z : Fin (n+1) → X) := nonatomicTrainingFallback D e default z
  let atom : Set (Fin (n+1) → X) := atomicIIDTraining D
  let predict (o : Fin n → Y) (z : Fin (n+1) → X) :=
    if z ∈ atom then atomicPredict (Fin.tail z) o (z 0)
    else transcriptMajority train lab w fallback o z
  have hAtomM : MeasurableSet atom := atomicIIDTraining_measurable D
  have hComplement : atomᶜ = hasNonatomicTraining (n := n) D := by
    unfold atom
    rw [atomicIIDTraining_eq_compl,compl_compl]
  refine ⟨predict,fun i => ⟨?_,?_⟩⟩
  · change AEMeasurable (fun z => if predict (train i z) z = lab i z then (1 : ℝ≥0∞) else 0) μ
    rw [← Measure.restrict_add_restrict_compl (μ := μ) hAtomM]
    apply aemeasurable_add_measure_iff.mpr
    constructor
    · let S : Set (Fin (n+1) → X) := {z | z ∈ atom ∧
        atomicPredict (Fin.tail z) (train i z) (z 0) = lab i z}
      have hSM : MeasurableSet S := atomicIID_correct_event_measurable D h hM atomicPredict hAtomMeas i
      have hSM' : Measurable (fun z => if z ∈ S then (1 : ℝ≥0∞) else 0) :=
        Measurable.ite hSM measurable_const measurable_const
      apply hSM'.aemeasurable.congr
      filter_upwards [ae_restrict_mem (μ := μ) hAtomM] with z hz
      by_cases hCorrect : atomicPredict (Fin.tail z) (train i z) (z 0) = lab i z
      · simp [predict,S,hz,hCorrect]
      · simp [predict,S,hz,hCorrect]
    · have hF : ∀ᵐ z ∂μ.restrict atomᶜ, fallback (train i z) z ≠ lab i z := by
        rw [hComplement]
        exact nonatomicTrainingFallback_wrong_ae D he heInj (hM i) default n
      have hDiff := transcriptMajority_success_aemeasurable (μ.restrict atomᶜ) train lab w fallback
        hPrefix hT hL hW i hF
      apply hDiff.congr
      filter_upwards [ae_restrict_mem (μ := μ) hAtomM.compl] with z hz
      have hn : z ∉ atom := hz
      simp only [predict,if_neg hn]
  · have hAtom' := (ae_restrict_iff' hAtomM).mp (hAtomGood i)
    have hGood : ∀ᵐ z ∂μ, (1/2 : ℝ) < (w i z).toReal → predict (train i z) z = lab i z := by
      filter_upwards [hAtom',hPath i] with z hA hP hz
      by_cases hZ : z ∈ atom
      · exact (if_pos hZ).trans (hA hZ hz)
      · exact (if_neg hZ).trans (transcriptMajority_of_target_interval train lab w fallback hz hP)
    exact (threshold_error_le_two μ (fun z => predict (train i z) z = lab i z)
      (w i) (hW i) (hOne i) hGood).trans
      (mul_le_mul_right (tsub_le_tsub_left (hLevel i) 1) 2)

section StandardBorel
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Under CH, every iid standard Borel marginal admits deterministic
targetwise majority rounding for uncountable standard Borel labels. -/
theorem iid_exists_targetwise_majority_of_CH_mixed
    {H : Set {h : X → Y // Measurable h}} [Nonempty (BorelConcept H)]
    (hCH : (𝔠 : Cardinal.{max u v}) = ℵ₁) (hY : ¬ Countable Y)
    (D : Measure X) [IsProbabilityMeasure D] (n : ℕ) {a : ℝ}
    (ha : let μ := Measure.pi (fun _ : Fin (n+1) => D)
          let h (f : BorelConcept H) := f.val.val
          a < sInf (FinitePrior.finitePriorValues μ (FinitePrior.trainingPath h) (FinitePrior.testPath h))) :
    let μ := Measure.pi (fun _ : Fin (n+1) => D)
    let h (f : BorelConcept H) := f.val.val
    ∃ predict : (Fin n → Y) → (Fin (n+1) → X) → Y, ∀ f : BorelConcept H,
      AEMeasurable (fun z => if predict (FinitePrior.trainingPath h z f) z = h f (z 0)
        then (1 : ℝ≥0∞) else 0) μ ∧
      (∫⁻ z, (if predict (FinitePrior.trainingPath h z f) z = h f (z 0)
        then (0 : ℝ≥0∞) else 1) ∂μ) ≤ 2*(1-ENNReal.ofReal a) := by
  refine borelConcept_with_countable_prefix_of_CH (H := H) hCH (fun hPref => ?_)
  let b := measurableEmbedding_embeddingReal Y
  letI : MeasurableEq Y := ⟨by
    change MeasurableSet {z : Y × Y | z.1 = z.2}
    simpa only [Function.comp_apply,b.injective.eq_iff] using measurableSet_eq_fun
      (b.measurable.comp measurable_fst) (b.measurable.comp measurable_snd)⟩
  obtain ⟨e,hE,hInj⟩ := exists_measurable_injection_into_uncountable (X := X) hY
  have hNE : Nonempty Y := by
    by_contra hn
    letI : IsEmpty Y := not_nonempty_iff.mp hn
    exact hY inferInstance
  exact iid_exists_targetwise_majority_mixed D n (fun f : BorelConcept H => f.val.val)
    (fun f => f.val.property) hPref e hE hInj (Classical.choice hNE) ha

end StandardBorel
end LeanPapers.DirectSums.Risk

