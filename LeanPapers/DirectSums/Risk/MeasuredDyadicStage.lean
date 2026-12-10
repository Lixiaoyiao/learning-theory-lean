import LeanPapers.DirectSums.Risk.MeasuredStageContraction
import LeanPapers.DirectSums.Risk.MeasuredCandidatePool
import LeanPapers.DirectSums.Risk.MeasuredRealizableCandidates

/-! Appendix B's dyadic one-inclusion stage for a general labeled probability measure. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
/-- The dyadic stage admits at most (64cdot 4^j) distinct labels at any input. -/
theorem measuredStageMenu_dyadic_card_le {E : Type*} [Fintype E] [Nonempty E] {T : ℕ}
    (j : ℕ) (predict : E → X → Y) (old : X → Finset Y)
    (s : LabeledSample X Y (T+1)) (i : Fin (T+1)) (x : X) :
    ((measuredStageMenu predict old (menuStageRate j) (menuStageThreshold j) s i x).card : ℝ) ≤
      64*(4:ℝ)^j := by
  have ha : 0 < menuStageThreshold j := div_pos (pow_pos (menuStageAccuracy_pos j) _) (by norm_num)
  refine le_of_mul_le_mul_right ?_ ha
  apply (finiteExpertStageMenu_card_mul_le _ _ _ _ _ _ _ _).trans_eq
  symm
  have h : menuStageAccuracy j * (2:ℝ)^j = 1/2 := by
    unfold menuStageAccuracy
    rw [pow_succ,mul_comm ((1/2:ℝ)^j),mul_assoc,← mul_pow]
    norm_num
  have hh : (4:ℝ)^j = ((2:ℝ)^j)^2 := by rw [← pow_mul,mul_comm j 2,pow_mul]; norm_num
  unfold menuStageThreshold
  rw [hh]
  calc
    _ = 4*(menuStageAccuracy j*(2:ℝ)^j)^2 := by ring
    _ = 1 := by rw [h]; norm_num

private def candidateScore {k : ℕ} (D : Measure (X × Y)) (A : Learner X Y k) (s : LabeledSample X Y k) : ℝ :=
  ∫ z : X × Y, error (A s z.1) z.2 ∂D

private theorem measurable_candidateLoss {k : ℕ} (A : Learner X Y k)
    (hA : Measurable (fun q : LabeledSample X Y k × X => A q.1 q.2)) :
    Measurable (fun p : LabeledSample X Y k × (X × Y) => error (A p.1 p.2.1) p.2.2) := by
  have hc : MeasurableSet {p : LabeledSample X Y k × (X × Y) | A p.1 p.2.1 = p.2.2} :=
    measurableSet_eq_fun (hA.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)
  unfold error
  exact Measurable.ite hc measurable_const measurable_const

omit [MeasurableSpace Y] [MeasurableEq Y] in
private theorem candidateLoss_abs_le (a b : Y) : |error a b| ≤ 1 := by
  by_cases h : a = b <;> simp [error,h]

omit [MeasurableEq Y] in
private theorem candidateScore_nonneg {k : ℕ} (D : Measure (X × Y)) (A : Learner X Y k)
    (s : LabeledSample X Y k) : 0 ≤ candidateScore D A s := by
  apply integral_nonneg
  intro z
  by_cases h : A s z.1 = z.2 <;> simp [error,h]

private theorem candidateScore_le_one {k : ℕ} (D : Measure (X × Y)) [IsProbabilityMeasure D] (A : Learner X Y k)
    (hA : Measurable (fun q : LabeledSample X Y k × X => A q.1 q.2)) (s : LabeledSample X Y k) :
    candidateScore D A s ≤ 1 := by
  have hi : Integrable (fun z : X × Y => error (A s z.1) z.2) D := Integrable.of_bound
    ((measurable_candidateLoss A hA).comp ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using candidateLoss_abs_le (A s z.1) z.2))
  have H := integral_mono hi (integrable_const 1)
    (fun (z : X × Y) => (le_abs_self _).trans (candidateLoss_abs_le (A s z.1) z.2))
  simpa [candidateScore] using H

private theorem candidateScore_iid {k : ℕ} (D : Measure (X × Y)) [IsProbabilityMeasure D] (A : Learner X Y k)
    (hA : Measurable (fun q : LabeledSample X Y k × X => A q.1 q.2)) :
    (∫ s, candidateScore D A s ∂Measure.pi (fun _ : Fin k => D)) =
      ∫ s : Fin (k+1) → X × Y, error (A (Fin.tail s) (s 0).1) (s 0).2
      ∂Measure.pi (fun _ : Fin (k+1) => D) := by
  let P := Measure.pi (fun _ : Fin k => D)
  let F (p : (X × Y) × LabeledSample X Y k) : ℝ := error (A p.2 p.1.1) p.1.2
  have hF : Integrable F (D.prod P) := Integrable.of_bound
    ((measurable_candidateLoss A hA).comp measurable_swap).aestronglyMeasurable
    1 (Filter.Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using candidateLoss_abs_le (A p.2 p.1.1) p.1.2))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X × Y) 0
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (k+1) => D)) (D.prod P) :=
    measurePreserving_piFinSuccAbove (fun _ => D) 0
  calc
    _ = ∫ p, F p ∂(D.prod P) := (integral_prod_symm F hF).symm
    _ = ∫ z : Fin (k+1) → X × Y, F (e z) ∂Measure.pi (fun _ => D) := (he.integral_comp' F).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with s
      change error (A (fun j => s ((0 : Fin (k+1)).succAbove j)) (s 0).1) (s 0).2 = _
      rw [Fin.succAbove_zero]
      rfl

private theorem candidateScore_probability {n k : ℕ} (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (A : Learner X Y k) (hA : Measurable (fun q : LabeledSample X Y k × X => A q.1 q.2))
    (h : X → Y) (hh : Measurable h)
    (hFit : ∀ D : Measure X, IsProbabilityMeasure D →
      (∫ x : Fin (k+1) → X, error (A (fun j => (x j.succ,h (x j.succ))) (x 0)) (h (x 0))
        ∂Measure.pi (fun _ => D)) ≤ 1/128)
    {R : Set (X × Y)} (hR : MeasurableSet R) (hCorrect : ∀ z ∈ R, h z.1 = z.2)
    (hMean : 64 ≤ (n:ℝ)*μ.real R) (hBlock : 2*(k:ℝ) ≤ (n:ℝ)*μ.real R) :
    (Measure.pi (fun _ : Fin n => μ)).real (subsequenceFailure n k (candidateScore (cond μ R) A)) ≤ 1/8 := by
  have hp : μ R ≠ 0 := by
    intro hzero
    norm_num [measureReal_def,hzero] at hMean
  let D := cond μ R
  letI : IsProbabilityMeasure D := cond_isProbabilityMeasure hp
  letI : IsProbabilityMeasure (D.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hm : Measurable (candidateScore D A) :=
    ((measurable_candidateLoss A hA).stronglyMeasurable.integral_prod_right' (ν := D)).measurable
  have hi : Integrable (candidateScore D A) (Measure.pi (fun _ : Fin k => D)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (candidateScore_nonneg D A s)]
      exact candidateScore_le_one D A hA s))
  have hf : (∫ s, candidateScore D A s ∂Measure.pi (fun _ : Fin k => D)) ≤ 1/128 := by
    rw [candidateScore_iid D A hA]
    exact (iid_cond_loss_eq_graph A hA h hh μ hR hp hCorrect).trans_le (hFit (D.map Prod.fst) inferInstance)
  exact measured_iid_subsequence_failure_le_one_eighth μ hR n k _ hm (candidateScore_nonneg D A) hi hf hMean hBlock

/-- A jointly measurable learner with the stated distribution-free realizable error at sample size n. -/
def HasMeasurableRealizableLearnerBound (H : Set (X → Y)) (d n : ℕ) : Prop :=
  ∃ A : Learner X Y n,
    Measurable (fun q : LabeledSample X Y n × X => A q.1 q.2) ∧
    ∀ D : Measure X, IsProbabilityMeasure D → ∀ h ∈ H,
      (∫ x : Fin (n+1) → X, error (A (fun j => (x j.succ,h (x j.succ))) (x 0)) (h (x 0))
        ∂Measure.pi (fun _ => D)) ≤ 2*(d:ℝ)/((n:ℝ)+1)

set_option maxHeartbeats 600000 in
/-- A measurable realizable learner at the candidate sample size yields the dyadic contraction
for independent candidate and update blocks. -/
theorem exists_measured_dyadic_menuStage_of_realizableLearner {H : Set (X → Y)}
    (hMeas : ∀ f ∈ H, Measurable f) {d : ℕ} (hd : 0 < d)
    (hRealizable : HasMeasurableRealizableLearnerBound H d (menuCandidateSize (2*d))) :
    ∃ A : Learner X Y (menuCandidateSize (2*d)),
      Measurable (fun q : LabeledSample X Y (menuCandidateSize (2*d)) × X => A q.1 q.2) ∧
      ∀ j (μ : Measure (X × Y)), IsProbabilityMeasure μ → ∀ h ∈ H, ∀ old : X → Finset Y,
      MeasurableSet {z : X × Y | z.2 ∈ old z.1} →
      (∫ b : LabeledSample X Y (menuStageBlockSize (2*d) j),
          measuredStageResidualRisk (menuStageBlockSize (2*d) j-1) μ (subsequencePredict A b) old
            (menuStageRate j) (menuStageThreshold j) h ∂Measure.pi (fun _ => μ)) ≤
          (∫ z, residualHit h old z ∂μ)/4 + 2*menuStageAccuracy j := by
  let k := menuCandidateSize (2*d)
  have hd' : 0 < 2*d := by omega
  obtain ⟨A,hA,hLearn⟩ := hRealizable
  refine ⟨A,hA,fun j μ hμ h hmem old ho => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  let n := menuStageBlockSize (2*d) j
  let T := n-1
  let ε := menuStageAccuracy j
  let a := ∫ z, residualHit h old z ∂μ
  let R : Set (X × Y) := {z | h z.1 = z.2 ∧ z.2 ∉ old z.1}
  let score := candidateScore (cond μ R) A
  let fail := subsequenceFailure n k score
  have hh : Measurable h := hMeas h hmem
  have hR : MeasurableSet R := (measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd).inter ho.compl
  have ha : a = μ.real R := by
    rw [← integral_indicator_one hR]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : h z.1 = z.2 ∧ z.2 ∉ old z.1
    · rw [Set.indicator_of_mem (show z ∈ R from hz)]
      simp only [residualHit,if_pos hz]
      rfl
    · rw [Set.indicator_of_notMem (show z ∉ R from hz)]
      simp only [residualHit,if_neg hz]
  have hAerr : (2*(d:ℝ))/((k:ℝ)+1) ≤ 1/128 := by
    have hK : (k:ℝ) = 256*(d:ℝ) := by unfold k menuCandidateSize; push_cast; ring
    rw [hK]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hfit (D : Measure X) (hDprob : IsProbabilityMeasure D) :
      (∫ x : Fin (k+1) → X, error (A (fun j => (x j.succ,h (x j.succ))) (x 0)) (h (x 0))
        ∂Measure.pi (fun _ => D)) ≤ 1/128 :=
    (hLearn D hDprob h hmem).trans hAerr
  have hα : 0 < menuStageThreshold j := div_pos (pow_pos (menuStageAccuracy_pos j) _) (by norm_num)
  have hn : 0 < n := menuStageBlockSize_pos hd' j
  have hcount : 64 ≤ (n:ℝ)*ε := by
    change 64 ≤ (menuStageBlockSize (2*d) j:ℝ)*menuStageAccuracy j
    rw [menuStageBlock_accuracy_eq]
    have hk : (128:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 128 ≤ k by
      unfold k menuCandidateSize
      omega)
    linarith
  have hblock : 2*(k:ℝ) ≤ (n:ℝ)*ε := by
    change 2*(menuCandidateSize (2*d):ℝ) ≤ (menuStageBlockSize (2*d) j:ℝ)*menuStageAccuracy j
    rw [menuStageBlock_accuracy_eq]
    linarith only [show 0 ≤ (menuCandidateSize (2*d):ℝ) by positivity]
  have hFail : MeasurableSet fail := by
    by_cases hzero : μ R = 0
    · have hz : cond μ R = 0 := by rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hzero,smul_zero]
      apply measurableSet_subsequenceFailure
      have hScore : candidateScore (0 : Measure (X × Y)) A = fun _ => 0 := by
        funext s
        exact integral_zero_measure _
      simpa only [score,hz,hScore] using (measurable_const : Measurable (fun _ : LabeledSample X Y k => (0:ℝ)))
    · letI : IsProbabilityMeasure (cond μ R) := cond_isProbabilityMeasure hzero
      exact measurableSet_subsequenceFailure ((measurable_candidateLoss A hA).stronglyMeasurable.integral_prod_right'
        (ν := cond μ R)).measurable
  have hGood (b : LabeledSample X Y n) (hb : b ∉ fail) : ∃ i : SubsequenceIndex n k,
      (∫ z, residualError h (subsequencePredict A b i) old z ∂μ) ≤ a/8 := by
    have hex : ∃ i : SubsequenceIndex n k, score (subsequenceSample b i) ≤ 1/8 := by
      simpa [fail,subsequenceFailure,not_forall,not_lt] using hb
    obtain ⟨i,hi⟩ := hex
    refine ⟨i,?_⟩
    have hEq : (∫ z, residualError h (subsequencePredict A b i) old z ∂μ) =
        μ.real R * score (subsequenceSample b i) := by
      calc
        _ = ∫ z : X × Y, R.indicator (fun z => error (A (subsequenceSample b i) z.1) z.2) z ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with z
          by_cases hh' : h z.1 = z.2 <;> by_cases hOld : z.2 ∈ old z.1 <;>
            by_cases hPred : A (subsequenceSample b i) z.1 = z.2 <;>
            simp [residualError,subsequencePredict,error,R,Set.indicator,hh',hOld,hPred]
        _ = _ := integral_indicator_eq_real_mul_cond μ hR _
    rw [hEq,← ha]
    have ha0 : 0 ≤ a := integral_nonneg (fun z => by
      unfold residualHit
      split <;> norm_num)
    rw [div_eq_mul_one_div a]
    exact mul_le_mul_of_nonneg_left hi ha0
  have hProb (hl : ε ≤ a) : (Measure.pi (fun _ : Fin n => μ)).real fail ≤ 1/8 := by
    have hle := mul_le_mul_of_nonneg_left (ha ▸ hl) (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    exact candidateScore_probability μ A hA h hh hfit hR (fun _ hz => hz.1)
      (hcount.trans hle) (hblock.trans hle)
  have hCon := measured_subsequenceStage_contraction (T := T) μ A hA old ho
    (menuStageRate_pos j) hα (menuStageAccuracy_pos j).le h hh fail hFail hProb hGood
  have hT : ((T+1:ℕ):ℝ) = (n:ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hn : n-1+1 = n)
  rw [hT] at hCon
  exact hCon.trans (by
    have hM := menuStage_mw_term_le hd' j
    linarith only [hM])

/-- One-inclusion with a countable pointwise loss core supplies the measurable realizable
learner used in the dyadic stage. The candidate training size is 256d. -/
theorem exists_measured_dyadic_oneInclusion_menuStage {H : Set (X → Y)} [Nonempty Y]
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {d : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) :
    ∃ A : Learner X Y (menuCandidateSize (2*d)),
      Measurable (fun q : LabeledSample X Y (menuCandidateSize (2*d)) × X => A q.1 q.2) ∧
      ∀ j (μ : Measure (X × Y)), IsProbabilityMeasure μ → ∀ h ∈ H, ∀ old : X → Finset Y,
      MeasurableSet {z : X × Y | z.2 ∈ old z.1} →
      (∫ b : LabeledSample X Y (menuStageBlockSize (2*d) j),
          measuredStageResidualRisk (menuStageBlockSize (2*d) j-1) μ (subsequencePredict A b) old
            (menuStageRate j) (menuStageThreshold j) h ∂Measure.pi (fun _ => μ)) ≤
          (∫ z, residualHit h old z ∂μ)/4 + 2*menuStageAccuracy j :=
  exists_measured_dyadic_menuStage_of_realizableLearner hMeas hd
    (exists_measurable_realizableLearner_le_twice_ds_div_succ hH hMeas hCore hD _)

end
end LeanPapers.DirectSums.Risk
