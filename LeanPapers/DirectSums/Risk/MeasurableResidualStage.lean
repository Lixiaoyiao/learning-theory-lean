import LeanPapers.DirectSums.Risk.MeasurableStageIID

/-! The population residual after the actual weighted menu stage. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {E X Y : Type*} [Fintype E] [Nonempty E]
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

private theorem indicator_integrable {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {r : A → Prop} [DecidablePred r] (hs : MeasurableSet {z | r z}) :
    Integrable (fun z => if r z then (1:ℝ) else 0) μ :=
  Integrable.of_bound (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
    1 (Filter.Eventually.of_forall (fun z => by by_cases h : r z <;> simp [h]))

omit [Fintype E] [Nonempty E] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
private theorem residual_row_ineq (h : X → Y) (predict : E → X → Y)
    (old new : X → Finset Y) (f : E) (z : X × Y) :
    residualHit h (fun x => old x ∪ new x) z ≤
      residualError h (predict f) old z + (menuReward predict old new z f : ℝ) := by
  by_cases hh : h z.1 = z.2 <;> by_cases ho : z.2 ∈ old z.1 <;>
    by_cases hn : z.2 ∈ new z.1 <;> by_cases hf : predict f z.1 = z.2 <;>
    simp [residualHit,residualError,menuReward,hh,ho,hn,hf]

set_option maxHeartbeats 900000 in
/-- With any candidate selected before the update block, the remaining population hit mass
is at most that candidate's old residual error plus the weighted-menu term. -/
theorem measuredStage_residual_le {T : ℕ} (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (predict : E → X → Y) (hp : ∀ i, Measurable (predict i))
    (old : X → Finset Y) (ho : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (h : X → Y) (hh : Measurable h) (f : E) :
    (∑ i : Fin (T+1), ∫ s, (∫ z, residualHit h
        (fun x => old x ∪ measuredStageMenu predict old η α s i x) z ∂μ)
      ∂(Measure.pi (fun _ : Fin (T+1) => μ))) / ((T+1:ℕ):ℝ) ≤
    (∫ z, residualError h (predict f) old z ∂μ) +
      (Real.log (Fintype.card E : ℝ) + ((T+1:ℕ):ℝ)*((Real.exp η-1)*α)) / (η*((T+1:ℕ):ℝ)) := by
  let P := Measure.pi (fun _ : Fin (T+1) => μ)
  let B (i : Fin (T+1)) (s : LabeledSample X Y (T+1)) (z : X × Y) :=
    residualHit h (fun x => old x ∪ measuredStageMenu predict old η α s i x) z
  let C (z : X × Y) := residualError h (predict f) old z
  let R (i : Fin (T+1)) (s : LabeledSample X Y (T+1)) (z : X × Y) :=
    (menuReward predict old (measuredStageMenu predict old η α s i) z f : ℝ)
  have hHit : MeasurableSet {z : X × Y | h z.1 = z.2} :=
    measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd
  have hPred : MeasurableSet {z : X × Y | predict f z.1 = z.2} :=
    measurableSet_eq_fun ((hp f).comp measurable_fst) measurable_snd
  have hC : Integrable C μ := by
    unfold C residualError
    apply indicator_integrable
    exact hHit.inter (ho.compl.inter hPred.compl)
  have hBset (i : Fin (T+1)) : MeasurableSet {p : LabeledSample X Y (T+1) × (X × Y) |
      h p.2.1 = p.2.2 ∧ p.2.2 ∉ old p.2.1 ∪ measuredStageMenu predict old η α p.1 i p.2.1} := by
    simpa only [Finset.mem_union] using (hHit.preimage measurable_snd).inter
      ((ho.preimage measurable_snd).union (measuredStageMenu_measurable predict hp old ho η hα i)).compl
  have hRset (i : Fin (T+1)) : MeasurableSet {p : LabeledSample X Y (T+1) × (X × Y) |
      predict f p.2.1 = p.2.2 ∧ p.2.2 ∉ old p.2.1 ∧
        p.2.2 ∉ measuredStageMenu predict old η α p.1 i p.2.1} :=
    (hPred.preimage measurable_snd).inter
      ((ho.preimage measurable_snd).compl.inter (measuredStageMenu_measurable predict hp old ho η hα i).compl)
  have hBP (i : Fin (T+1)) : Integrable (Function.uncurry (B i)) (P.prod μ) := by
    unfold B Function.uncurry residualHit
    apply indicator_integrable
    exact hBset i
  have hRP (i : Fin (T+1)) : Integrable (Function.uncurry (R i)) (P.prod μ) := by
    unfold R Function.uncurry menuReward
    push_cast
    exact indicator_integrable (r := fun p : LabeledSample X Y (T+1) × (X × Y) =>
      predict f p.2.1 = p.2.2 ∧ p.2.2 ∉ old p.2.1 ∧
        p.2.2 ∉ measuredStageMenu predict old η α p.1 i p.2.1) (hRset i)
  have hpoint (i : Fin (T+1)) (s : LabeledSample X Y (T+1)) :
      (∫ z, B i s z ∂μ) ≤ (∫ z, C z ∂μ) + (∫ z, R i s z ∂μ) := by
    have hB : Integrable (B i s) μ := by
      unfold B residualHit
      apply indicator_integrable
      exact (hBset i).preimage ((measurable_const (a := s)).prodMk measurable_id)
    have hR : Integrable (R i s) μ := by
      unfold R menuReward
      push_cast
      apply indicator_integrable
      exact (hRset i).preimage ((measurable_const (a := s)).prodMk measurable_id)
    rw [← integral_add hC hR]
    exact integral_mono hB (hC.add hR) (residual_row_ineq h predict old _ f)
  have hsum : (∑ i : Fin (T+1), ∫ s, (∫ z, B i s z ∂μ) ∂P) ≤
      ∑ i : Fin (T+1), ((∫ z, C z ∂μ) + ∫ s, (∫ z, R i s z ∂μ) ∂P) := by
    apply Finset.sum_le_sum
    intro i _
    have hRi : Integrable (fun s => ∫ z, R i s z ∂μ) P := (hRP i).integral_prod_left
    have hBi : Integrable (fun s => ∫ z, B i s z ∂μ) P := (hBP i).integral_prod_left
    calc
      _ ≤ ∫ s, ((∫ z, C z ∂μ) + ∫ z, R i s z ∂μ) ∂P :=
        integral_mono hBi ((integrable_const _).add hRi) (hpoint i)
      _ = _ := by rw [integral_add (integrable_const _) hRi,integral_const,probReal_univ,one_smul]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, add_div]
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact add_le_add le_rfl (measuredStage_reward_le μ predict hp old ho hη hα f)

end
end LeanPapers.DirectSums.Risk
