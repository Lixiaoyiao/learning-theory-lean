import LeanPapers.DirectSums.Risk.MeasurableStageRegret
import LeanPapers.DirectSums.Risk.MeasurableSubsequenceMenu
import Mathlib.MeasureTheory.Integral.Pi

/-! Population regret of the actual fresh-draw stage on general measurable spaces. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

private theorem boundedReal_integrable {μ : Measure Z} [IsFiniteMeasure μ] {f : Z → ℝ}
    (hm : Measurable f) (hb : ∀ q, |f q| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun q => by simpa using hb q))

private theorem stage_integral_insert {T : ℕ} (μ : Measure Z) [IsProbabilityMeasure μ]
    (i : Fin (T+1)) (f : (Fin (T+1) → Z) → ℝ)
    (hf : Integrable f (Measure.pi (fun _ : Fin (T+1) => μ))) :
    (∫ q, f q ∂(Measure.pi (fun _ : Fin (T+1) => μ))) =
    ∫ z, (∫ q, f (i.insertNth z q) ∂(Measure.pi (fun _ : Fin T => μ))) ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T+1) => Z) i).symm
  have he : MeasurePreserving e (μ.prod (Measure.pi (fun _ : Fin T => μ))) (Measure.pi (fun _ : Fin (T+1) => μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm
  rw [← he.integral_comp' (f := e) f]
  exact integral_prod (f ∘ e) ((he.integrable_comp_emb e.measurableEmbedding).mpr hf)

/-- A fresh observation and the current sample coordinate have equal expected score
whenever the rule ignores that coordinate before making its prediction. -/
theorem integral_predictable_iid_score {T : ℕ} (μ : Measure Z) [IsProbabilityMeasure μ]
    (i : Fin (T+1)) (F : (Fin (T+1) → Z) → Z → ℝ)
    (hF : Measurable (fun q : (Fin (T+1) → Z) × Z => F q.1 q.2))
    (hb : ∀ s z, |F s z| ≤ 1)
    (hcausal : ∀ q z' z, F (i.insertNth z' q) z = F (i.insertNth z q) z) :
    (∫ s, (∫ z, F s z ∂μ) ∂(Measure.pi (fun _ : Fin (T+1) => μ))) =
      ∫ s, F s (s i) ∂(Measure.pi (fun _ : Fin (T+1) => μ)) := by
  let P := Measure.pi (fun _ : Fin (T+1) => μ)
  have hj : Integrable (Function.uncurry F) (P.prod μ) :=
    boundedReal_integrable hF (fun x => hb x.1 x.2)
  have htrain : Integrable (fun s => F s (s i)) P :=
    boundedReal_integrable (hF.comp (measurable_id.prodMk (measurable_pi_apply i))) (fun s => hb s (s i))
  change (∫ s, (∫ z, F s z ∂μ) ∂P) = ∫ s, F s (s i) ∂P
  rw [integral_integral_swap hj, stage_integral_insert μ i _ htrain]
  apply integral_congr_ae
  filter_upwards [] with z
  have hiz : Integrable (fun s => F s z) P :=
    boundedReal_integrable (hF.comp (measurable_id.prodMk measurable_const)) (fun s => hb s z)
  rw [stage_integral_insert μ i _ hiz]
  simp only [Fin.insertNth_apply_same,hcausal,integral_const,probReal_univ,one_smul]

/-- A pointwise bound on cumulative predictable reward transfers to an average of
fresh-draw rewards. -/
theorem integral_predictable_iid_average_le {T : ℕ} (μ : Measure Z) [IsProbabilityMeasure μ]
    (F : Fin (T+1) → (Fin (T+1) → Z) → Z → ℝ)
    (hF : ∀ i, Measurable (Function.uncurry (F i))) (hb : ∀ i s z, |F i s z| ≤ 1)
    (hcausal : ∀ i q z' z, F i (i.insertNth z' q) z = F i (i.insertNth z q) z)
    (C : ℝ) (hC : ∀ s, (∑ i, F i s (s i)) ≤ C) :
    (∑ i, ∫ s, (∫ z, F i s z ∂μ) ∂(Measure.pi (fun _ : Fin (T+1) => μ))) / ((T+1:ℕ):ℝ) ≤
      C / ((T+1:ℕ):ℝ) := by
  let P := Measure.pi (fun _ : Fin (T+1) => μ)
  have hi (i : Fin (T+1)) : Integrable (fun s => F i s (s i)) P :=
    boundedReal_integrable ((hF i).comp (measurable_id.prodMk (measurable_pi_apply i))) (fun s => hb i s (s i))
  have hM : (∫ s, ∑ i, F i s (s i) ∂P) ≤ C := by
    have H := integral_mono (integrable_finset_sum (μ := P) Finset.univ (fun i _ => hi i))
      (integrable_const C) hC
    simpa only [integral_const,probReal_univ,one_smul] using H
  have H : (∑ i, ∫ s, (∫ z, F i s z ∂μ) ∂P) ≤ C := by
    calc
      _ = ∑ i, ∫ s, F i s (s i) ∂P :=
        Finset.sum_congr rfl (fun i _ => integral_predictable_iid_score μ i (F i) (hF i) (hb i) (hcausal i))
      _ = ∫ s, ∑ i, F i s (s i) ∂P := (integral_finset_sum Finset.univ (fun i _ => hi i)).symm
      _ ≤ _ := hM
  exact div_le_div_of_nonneg_right H (by positivity)

variable {E X Y : Type*} [Fintype E] [Nonempty E]
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

private theorem measurable_measuredStageReward {T : ℕ}
    (predict : E → X → Y) (hp : ∀ i, Measurable (predict i))
    (old : X → Finset Y) (ho : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    (η : ℝ) {α : ℝ} (hα : 0 < α) (i : Fin (T+1)) (f : E) :
    Measurable (fun q : LabeledSample X Y (T+1) × (X × Y) =>
      (menuReward predict old (measuredStageMenu predict old η α q.1 i) q.2 f : ℝ)) := by
  have hc : MeasurableSet {q : LabeledSample X Y (T+1) × (X × Y) | predict f q.2.1 = q.2.2} :=
    measurableSet_eq_fun ((hp f).comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd)
  have ho' := (ho.preimage measurable_snd : MeasurableSet {q : LabeledSample X Y (T+1) × (X × Y) |
    q.2.2 ∈ old q.2.1}).compl
  have hn := (measuredStageMenu_measurable predict hp old ho η hα i).compl
  unfold menuReward
  push_cast
  exact Measurable.ite (hc.inter (ho'.inter hn)) measurable_const measurable_const

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
private theorem measuredStage_sum_reward {T : ℕ} (predict : E → X → Y) (old : X → Finset Y)
    (η α : ℝ) (s : LabeledSample X Y (T+1)) (f : E) :
    (∑ i : Fin (T+1), (menuReward predict old (measuredStageMenu predict old η α s i) (s i) f : ℝ)) =
    (finiteExpertStageCounts (fun _ => predict) (fun _ => old) η α expertUpdateSample (T+1) s f : ℝ) := by
  have ht (t : ℕ) : finiteExpertStageCounts (fun _ => predict) (fun _ => old) η α expertUpdateSample t s f =
      ∑ j ∈ Finset.range t, menuReward predict old
        (finiteExpertStageMenu (fun _ => predict) (fun _ => old) η α expertUpdateSample j s)
        (expertUpdateSample j s) f := by
    induction t with
    | zero => simp [finiteExpertStageCounts]
    | succ t ih =>
      rw [finiteExpertStageCounts,Finset.sum_range_succ]
      exact congrArg (· + _) ih
  rw [ht]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [expertUpdateSample,dif_pos i.isLt,Fin.eta]
  rfl

set_option maxHeartbeats 800000 in
/-- Expected omitted correct mass of a fixed candidate on a fresh draw at a uniform stage round. -/
theorem measuredStage_reward_le {T : ℕ} (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (predict : E → X → Y) (hp : ∀ i, Measurable (predict i))
    (old : X → Finset Y) (ho : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    {η α : ℝ} (hη : 0 < η) (hα : 0 < α) (f : E) :
    (∑ i : Fin (T+1), ∫ s : LabeledSample X Y (T+1),
      (∫ z : X × Y, (menuReward predict old (measuredStageMenu predict old η α s i) z f : ℝ) ∂μ)
      ∂(Measure.pi (fun _ : Fin (T+1) => μ))) / ((T+1:ℕ):ℝ) ≤
    (Real.log (Fintype.card E : ℝ) + ((T+1:ℕ):ℝ)*((Real.exp η-1)*α)) / (η*((T+1:ℕ):ℝ)) := by
  let F (i : Fin (T+1)) (s : LabeledSample X Y (T+1)) (z : X × Y) :=
    (menuReward predict old (measuredStageMenu predict old η α s i) z f : ℝ)
  have hm (i : Fin (T+1)) : Measurable (Function.uncurry (F i)) :=
    measurable_measuredStageReward predict hp old ho η hα i f
  have hb (i : Fin (T+1)) (s : LabeledSample X Y (T+1)) (z : X × Y) : |F i s z| ≤ 1 := by
    rcases menuReward_eq_zero_or_one predict old (measuredStageMenu predict old η α s i) z f with H|H <;>
    simp [F,H]
  have hcausal (i : Fin (T+1)) (q : LabeledSample X Y T) (z' z : X × Y) :
      F i (i.insertNth z' q) z = F i (i.insertNth z q) z := by
    simp only [F,measuredStageMenu_insert predict old η α q i z' z]
  let C := (Real.log (Fintype.card E : ℝ) + ((T+1:ℕ):ℝ)*((Real.exp η-1)*α)) / η
  have hC (s : LabeledSample X Y (T+1)) : (∑ i, F i s (s i)) ≤ C :=
    (measuredStage_sum_reward predict old η α s f).trans_le
      (finiteExpertStage_reward_le (fun _ => predict) (fun _ => old) hη hα expertUpdateSample s (T+1) f)
  rw [div_mul_eq_div_div]
  exact integral_predictable_iid_average_le μ F hm hb hcausal C hC

end
end LeanPapers.DirectSums.Risk
