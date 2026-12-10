import LeanPapers.DirectSums.Risk.MeasurableResidualStage

/-! Averaging the one-stage comparator bound over independent candidate samples. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
variable [Fintype E] [Nonempty E]

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
private theorem measuredHit_nonneg {h : X → Y} {L : X → Finset Y} (z : X × Y) :
    0 ≤ residualHit h L z := by
  unfold residualHit
  split <;> norm_num

private theorem bounded_indicator_integrable {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ] {P : Z → Prop} [DecidablePred P]
    (hm : MeasurableSet {z | P z}) : Integrable (fun z => if P z then (1:ℝ) else 0) μ :=
  Integrable.of_bound (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable
    1 (Filter.Eventually.of_forall (fun z => by by_cases hp : P z <;> simp [hp]))

omit [MeasurableEq Y] in
/-- The population residual risk averaged over the update samples and uniform round. -/
def measuredStageResidualRisk (T : ℕ) (μ : Measure (X × Y))
    (predict : E → X → Y) (old : X → Finset Y) (η α : ℝ) (h : X → Y) : ℝ :=
  (∑ i : Fin (T+1), ∫ s : LabeledSample X Y (T+1),
    (∫ z, residualHit h (fun x => old x ∪ measuredStageMenu predict old η α s i x) z ∂μ)
    ∂(Measure.pi (fun _ : Fin (T+1) => μ))) / ((T+1 : ℕ) : ℝ)

private theorem measuredStageResidualRisk_le_old {T : ℕ} (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (predict : E → X → Y) (hp : ∀ i, Measurable (predict i))
    (old : X → Finset Y) (ho : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    (η : ℝ) {α : ℝ} (hα : 0 < α) (h : X → Y) (hh : Measurable h) :
    measuredStageResidualRisk T μ predict old η α h ≤ ∫ z, residualHit h old z ∂μ := by
  let S := LabeledSample X Y (T+1)
  let P := Measure.pi (fun _ : Fin (T+1) => μ)
  let a := ∫ z, residualHit h old z ∂μ
  let B (i : Fin (T+1)) (s : S) (z : X × Y) :=
    residualHit h (fun x => old x ∪ measuredStageMenu predict old η α s i x) z
  have hHit : MeasurableSet {z : X × Y | h z.1 = z.2} :=
    measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd
  have ha : Integrable (residualHit h old) μ := by
    unfold residualHit
    apply bounded_indicator_integrable
    exact hHit.inter ho.compl
  have hBM (i : Fin (T+1)) :
      MeasurableSet {p : S × (X × Y) |
        h p.2.1 = p.2.2 ∧ p.2.2 ∉ old p.2.1 ∪ measuredStageMenu predict old η α p.1 i p.2.1} := by
    simpa only [Finset.mem_union] using (hHit.preimage measurable_snd).inter
      ((ho.preimage measurable_snd).union (measuredStageMenu_measurable predict hp old ho η hα i)).compl
  have hBP (i : Fin (T+1)) : Integrable (Function.uncurry (B i)) (P.prod μ) := by
    unfold Function.uncurry B residualHit
    apply bounded_indicator_integrable
    exact hBM i
  have hinner (i : Fin (T+1)) (s : S) : (∫ z, B i s z ∂μ) ≤ a := by
    have hi : Integrable (B i s) μ := by
      unfold B residualHit
      apply bounded_indicator_integrable
      exact (hBM i).preimage ((measurable_const (a := s)).prodMk measurable_id)
    apply integral_mono hi ha
    intro z
    by_cases hc : h z.1 = z.2 <;> by_cases h₀ : z.2 ∈ old z.1 <;>
      simp [B,residualHit,hc,h₀]
    split <;> norm_num
  have houter (i : Fin (T+1)) : (∫ s, (∫ z, B i s z ∂μ) ∂P) ≤ a := by
    have H := integral_mono (hBP i).integral_prod_left (integrable_const a) (hinner i)
    simpa only [integral_const,probReal_univ,one_smul] using H
  unfold measuredStageResidualRisk
  change (∑ i, ∫ s, (∫ z, B i s z ∂μ) ∂P) / ((T+1:ℕ):ℝ) ≤ a
  apply (div_le_iff₀ (by positivity)).mpr
  exact (Finset.sum_le_sum (fun i _ => houter i)).trans_eq (by simp [nsmul_eq_mul,mul_comm])

private theorem integrable_subsequenceStageRisk {n k T : ℕ} [Nonempty (SubsequenceIndex n k)]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (A : Learner X Y k) (hA : Measurable (fun q : LabeledSample X Y k × X => A q.1 q.2))
    (old : X → Finset Y) (ho : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    (η : ℝ) {α : ℝ} (hα : 0 < α) (h : X → Y) (hh : Measurable h) :
    Integrable (fun b => measuredStageResidualRisk T μ (subsequencePredict A b) old η α h)
      (Measure.pi (fun _ : Fin n => μ)) := by
  let S := LabeledSample X Y (T+1)
  let G := LabeledSample X Y n
  let P := Measure.pi (fun _ : Fin (T+1) => μ)
  let Q := Measure.pi (fun _ : Fin n => μ)
  let B (i : Fin (T+1)) (b : G) (s : S) (z : X × Y) :=
    residualHit h (fun x => old x ∪ measuredStageMenu (subsequencePredict A b) old η α s i x) z
  have hHit : MeasurableSet {z : X × Y | h z.1 = z.2} :=
    measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd
  have hBM (i : Fin (T+1)) : MeasurableSet {p : (G × S) × (X × Y) |
      h p.2.1 = p.2.2 ∧ p.2.2 ∉ old p.2.1 ∪
        measuredStageMenu (subsequencePredict A p.1.1) old η α p.1.2 i p.2.1} := by
    simpa only [Finset.mem_union] using (hHit.preimage measurable_snd).inter
      ((ho.preimage measurable_snd).union (measurableMenuGraph_subsequenceStage A hA old ho η hα i)).compl
  have hJoint (i : Fin (T+1)) : Measurable (fun p : (G × S) × (X × Y) => B i p.1.1 p.1.2 p.2) := by
    unfold B residualHit
    exact Measurable.ite (hBM i) measurable_const measurable_const
  have hInner (i : Fin (T+1)) : StronglyMeasurable (fun p : G × S => ∫ z, B i p.1 p.2 z ∂μ) :=
    (hJoint i).stronglyMeasurable.integral_prod_right'
  have hOuter (i : Fin (T+1)) : StronglyMeasurable (fun b : G => ∫ s, (∫ z, B i b s z ∂μ) ∂P) :=
    (hInner i).integral_prod_right'
  have hrow (i : Fin (T+1)) (b : G) (s : S) : |∫ z, B i b s z ∂μ| ≤ 1 := by
    rw [abs_of_nonneg (integral_nonneg measuredHit_nonneg)]
    have hi : Integrable (B i b s) μ := by
      unfold B residualHit
      apply bounded_indicator_integrable
      exact (hBM i).preimage ((measurable_const (a := (b,s))).prodMk measurable_id)
    have H := integral_mono hi (integrable_const 1) (fun z => by
      unfold B residualHit
      split <;> norm_num)
    simpa using H
  have hPer (i : Fin (T+1)) : Integrable (fun b : G => ∫ s, (∫ z, B i b s z ∂μ) ∂P) Q := by
    apply Integrable.of_bound (hOuter i).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro b
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => integral_nonneg measuredHit_nonneg))]
    have hI : Integrable (fun s : S => ∫ z, B i b s z ∂μ) P :=
      Integrable.of_bound ((hInner i).comp_measurable
        ((measurable_const (a := b)).prodMk measurable_id)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall (fun s => by simpa using hrow i b s))
    have H := integral_mono hI (integrable_const 1) (fun s => (le_abs_self _).trans (hrow i b s))
    simpa using H
  exact (integrable_finset_sum Finset.univ (fun i _ => hPer i)).div_const _

set_option maxHeartbeats 600000 in
/-- Independent candidate and update blocks contract the uncovered mass. The premise
records the candidate-block failure probability at the required residual error. -/
theorem measured_subsequenceStage_contraction {n k T : ℕ} [Nonempty (SubsequenceIndex n k)]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (A : Learner X Y k) (hA : Measurable (fun q : LabeledSample X Y k × X => A q.1 q.2))
    (old : X → Finset Y) (ho : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    {η α ε : ℝ} (hη : 0 < η) (hα : 0 < α) (hε : 0 ≤ ε) (h : X → Y) (hh : Measurable h)
    (fail : Set (LabeledSample X Y n)) (hFail : MeasurableSet fail)
    (hProb : ε ≤ (∫ z, residualHit h old z ∂μ) →
      (Measure.pi (fun _ : Fin n => μ)).real fail ≤ 1/8)
    (hGood : ∀ b ∉ fail, ∃ i : SubsequenceIndex n k,
      (∫ z, residualError h (subsequencePredict A b i) old z ∂μ) ≤ (∫ z, residualHit h old z ∂μ)/8) :
    (∫ b : LabeledSample X Y n, measuredStageResidualRisk T μ (subsequencePredict A b) old η α h
      ∂(Measure.pi (fun _ : Fin n => μ))) ≤
      (∫ z, residualHit h old z ∂μ)/4 + ε +
      (Real.log (Fintype.card (SubsequenceIndex n k):ℝ) + ((T+1:ℕ):ℝ)*((Real.exp η-1)*α)) /
        (η*((T+1:ℕ):ℝ)) := by
  let G := LabeledSample X Y n
  let Q := Measure.pi (fun _ : Fin n => μ)
  let a := ∫ z, residualHit h old z ∂μ
  let M := (Real.log (Fintype.card (SubsequenceIndex n k):ℝ) + ((T+1:ℕ):ℝ)*((Real.exp η-1)*α)) /
        (η*((T+1:ℕ):ℝ))
  let R (b : G) := measuredStageResidualRisk T μ (subsequencePredict A b) old η α h
  have hp (b : G) (i : SubsequenceIndex n k) : Measurable (subsequencePredict A b i) :=
    (measurable_subsequencePredict A hA i).comp ((measurable_const (a := b)).prodMk measurable_id)
  have hR : Integrable R Q := integrable_subsequenceStageRisk μ A hA old ho η hα h hh
  have ha : 0 ≤ a := integral_nonneg measuredHit_nonneg
  have hlog : 0 ≤ Real.log (Fintype.card (SubsequenceIndex n k):ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have he : 0 ≤ Real.exp η-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hη.le)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hOld (b : G) : R b ≤ a := measuredStageResidualRisk_le_old μ (subsequencePredict A b) (hp b) old ho η hα h hh
  change (∫ b, R b ∂Q) ≤ a/4 + ε + M
  by_cases hLarge : ε ≤ a
  · let g : G → ℝ := fail.indicator (fun _ => 1)
    have hg : Integrable g Q := (integrable_const 1).indicator hFail
    have hprob := hProb hLarge
    have hInner (b : G) : R b ≤ a/8 + M + a*g b := by
      by_cases hb : b ∈ fail
      · have hgOne : g b = 1 := Set.indicator_of_mem hb _
        rw [hgOne,mul_one]
        linarith only [hOld b,hM,ha]
      · obtain ⟨i,hi⟩ := hGood b hb
        have hRow : R b ≤ (∫ z, residualError h (subsequencePredict A b i) old z ∂μ) + M :=
          measuredStage_residual_le μ (subsequencePredict A b) (hp b) old ho hη hα h hh i
        have hgZero : g b = 0 := Set.indicator_of_notMem hb _
        simpa only [hgZero,mul_zero,add_zero] using hRow.trans (add_le_add_left hi M)
    have hI : (∫ b, R b ∂Q) ≤ ∫ b : G, (a/8+M) + a*g b ∂Q :=
      integral_mono hR ((integrable_const (a/8+M)).add (hg.const_mul a)) hInner
    have hG : (∫ b, g b ∂Q) = Q.real fail := integral_indicator_one (μ := Q) hFail
    have hInt : (∫ b : G, (a/8+M) + a*g b ∂Q) = a/8+M + a*Q.real fail := by
      rw [integral_add (f := fun _ : G => a/8+M) (g := fun b : G => a*g b)
        (integrable_const _) (hg.const_mul a),integral_const,probReal_univ,one_smul,integral_const_mul,hG]
    rw [hInt] at hI
    change Q.real fail ≤ 1/8 at hprob
    have H := mul_le_mul_of_nonneg_left hprob ha
    linarith only [hI,H,hε]
  · have hI := integral_mono hR (integrable_const a) hOld
    rw [integral_const,probReal_univ,one_smul] at hI
    linarith only [hI,hLarge,ha,hM]

end
end LeanPapers.DirectSums.Risk
