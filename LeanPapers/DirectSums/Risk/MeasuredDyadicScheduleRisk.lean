import LeanPapers.DirectSums.Risk.MeasuredDyadicSchedule
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Integration over the actual labeled blocks and round seed of a dyadic stage. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem stageBound_integrable {A : Type*} [MeasurableSpace A]
    {ρ : Measure A} [IsFiniteMeasure ρ] {F : A → ℝ} (hM : Measurable F)
    (hB : ∀ a, |F a| ≤ 1) : Integrable F ρ :=
  Integrable.of_bound hM.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun a => by simpa only [Real.norm_eq_abs] using hB a))

private theorem integral_uniformIndex_eq_average {T : ℕ} (g : Fin (T+1) → ℝ) :
    (∫ i, g i ∂uniformIndexLaw T) = (∑ i, g i) / ((T+1:ℕ):ℝ) := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,div_eq_mul_inv,mul_comm]
  exact (Finset.sum_mul _ _ _).symm

/-- Integrating through the concrete first-block, update-block, and uniform-round law reduces
to the finite round average in the one-stage bound. -/
theorem measuredDyadicStageLaw_integral_eq_average (d j : ℕ) (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (F : MeasuredDyadicStageInput X Y d j → ℝ) (hF : Measurable F) (hB : ∀ a, |F a| ≤ 1) :
    (∫ a, F a ∂measuredDyadicStageLaw d j μ) =
    ∫ b, ((∑ i : Fin ((menuStageBlockSize (2*d) j-1)+1), ∫ s, F ((b,s),i)
        ∂Measure.pi (fun _ : Fin ((menuStageBlockSize (2*d) j-1)+1) => μ)) /
      (((menuStageBlockSize (2*d) j-1)+1:ℕ):ℝ))
      ∂Measure.pi (fun _ : Fin (menuStageBlockSize (2*d) j) => μ) := by
  let n := menuStageBlockSize (2*d) j
  let T := n-1
  let P := Measure.pi (fun _ : Fin n => μ)
  let Q := Measure.pi (fun _ : Fin (T+1) => μ)
  let I := uniformIndexLaw T
  have hFI : Integrable F ((P.prod Q).prod I) := stageBound_integrable hF hB
  change (∫ a, F a ∂(P.prod Q).prod I) =
    ∫ b, ((∑ i : Fin (T+1), ∫ s, F ((b,s),i) ∂Q) / ((T+1:ℕ):ℝ)) ∂P
  rw [integral_prod F hFI, integral_prod _ hFI.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [] with b
  have hPQ (i : Fin (T+1)) : Integrable (fun s => F ((b,s),i)) Q :=
    stageBound_integrable (hF.comp (((measurable_const (a := b)).prodMk measurable_id).prodMk
      (measurable_const (a := i)))) (fun s => hB ((b,s),i))
  calc
    _ = ∫ s, ((∑ i : Fin (T+1), F ((b,s),i)) / ((T+1:ℕ):ℝ)) ∂Q := by
      apply integral_congr_ae
      filter_upwards [] with s
      exact integral_uniformIndex_eq_average (fun i => F ((b,s),i))
    _ = _ := by rw [integral_div,integral_finset_sum Finset.univ (fun i _ => hPQ i)]

variable [MeasurableEq Y]

private theorem measurable_stageResidual {G : Type*} [MeasurableSpace G] (h : X → Y) (hh : Measurable h)
    (L : G → X → Finset Y) (hL : MeasurableMenuGraph L) :
    Measurable (fun p : G × (X × Y) => residualHit h (L p.1) p.2) := by
  have heq : MeasurableSet {p : G × (X × Y) | h p.2.1 = p.2.2} :=
    measurableSet_eq_fun (hh.comp (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd)
  unfold residualHit
  exact Measurable.ite (heq.inter hL.compl) measurable_const measurable_const

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
private theorem residualHit_abs_le (h : X → Y) (L : X → Finset Y) (z : X × Y) :
    |residualHit h L z| ≤ 1 := by
  unfold residualHit
  split <;> norm_num

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
private theorem residualHit_nonnegative (h : X → Y) (L : X → Finset Y) (z : X × Y) :
    0 ≤ residualHit h L z := by
  unfold residualHit
  split <;> norm_num

private theorem stageResidual_integral_bounded {G : Type*} [MeasurableSpace G]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (h : X → Y) (hh : Measurable h)
    (L : G → X → Finset Y) (hL : MeasurableMenuGraph L) :
    Measurable (fun g => ∫ z, residualHit h (L g) z ∂μ) ∧
    ∀ g, |∫ z, residualHit h (L g) z ∂μ| ≤ 1 := by
  have H := measurable_stageResidual h hh L hL
  refine ⟨(H.stronglyMeasurable.integral_prod_right').measurable, fun g => ?_⟩
  have hi : Integrable (residualHit h (L g)) μ := stageBound_integrable
    (H.comp ((measurable_const (a := g)).prodMk measurable_id))
    (residualHit_abs_le h (L g))
  rw [abs_of_nonneg (integral_nonneg (residualHit_nonnegative h (L g)))]
  have hI := integral_mono hi (integrable_const 1)
    (fun z => (le_abs_self _).trans (residualHit_abs_le h (L g) z))
  simpa only [integral_const,probReal_univ,one_smul] using hI

/-- The one-stage bound applies to the actual joint stage input law including its seed. -/
theorem measuredDyadicStep_residual_le {d : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (hA : Measurable (fun q : LabeledSample X Y (menuCandidateSize (2*d)) × X => A q.1 q.2))
    (j : ℕ) (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (h : X → Y) (hh : Measurable h)
    (old : X → Finset Y) (ho : MeasurableSet {z : X × Y | z.2 ∈ old z.1})
    (hBound : (∫ b : LabeledSample X Y (menuStageBlockSize (2*d) j),
          measuredStageResidualRisk (menuStageBlockSize (2*d) j-1) μ (subsequencePredict A b) old
            (menuStageRate j) (menuStageThreshold j) h ∂Measure.pi (fun _ => μ)) ≤
          (∫ z, residualHit h old z ∂μ)/4 + 2*menuStageAccuracy j) :
    (∫ a, (∫ z, residualHit h (fun x => old x ∪ measuredDyadicStep A j a old x) z ∂μ)
      ∂measuredDyadicStageLaw d j μ) ≤ (∫ z, residualHit h old z ∂μ)/4 + 2*menuStageAccuracy j := by
  let L (a : MeasuredDyadicStageInput X Y d j) x := old x ∪ measuredDyadicStep A j a old x
  let F (a : MeasuredDyadicStageInput X Y d j) := ∫ z, residualHit h (L a) z ∂μ
  have hNew := measurableMenuGraph_dyadicStep A hA j id measurable_id (fun _ => old) (ho.preimage measurable_snd)
  have hL : MeasurableMenuGraph L := by
    simpa only [MeasurableMenuGraph,L,Finset.mem_union,Set.setOf_or,id_eq] using
      (ho.preimage (measurable_snd : Measurable (Prod.snd : MeasuredDyadicStageInput X Y d j × (X × Y) → X × Y))).union hNew
  obtain ⟨hM,hB⟩ := stageResidual_integral_bounded μ h hh L hL
  exact (measuredDyadicStageLaw_integral_eq_average d j μ F hM hB).trans_le hBound

omit [MeasurableEq Y] in
/-- Expected unrecovered comparator hit mass after the first k stages. -/
def measuredDyadicPrefixRisk {d : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (J k : ℕ) (μ : Measure (X × Y)) (h : X → Y) : ℝ :=
  ∫ tape, (∫ z, residualHit h (measuredDyadicPrefix A tape k) z ∂μ) ∂measuredDyadicTapeLaw d J μ

omit [MeasurableEq Y] in
private theorem integral_dyadicTape_split {d J : ℕ} (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (i : Fin (J+1)) (F : MeasuredDyadicTape X Y d (J+1) → ℝ)
    (hF : Integrable F (measuredDyadicTapeLaw d (J+1) μ)) :
    (∫ tape, F tape ∂measuredDyadicTapeLaw d (J+1) μ) =
    ∫ prev, (∫ stage, F (i.insertNth stage prev) ∂measuredDyadicStageLaw d i.val μ)
      ∂Measure.pi (fun j : Fin J => measuredDyadicStageLaw d (i.succAbove j).val μ) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun j : Fin (J+1) => MeasuredDyadicStageInput X Y d j.val) i).symm
  let U := measuredDyadicStageLaw d i.val μ
  let P := Measure.pi (fun j : Fin J => measuredDyadicStageLaw d (i.succAbove j).val μ)
  have he : MeasurePreserving e (U.prod P) (measuredDyadicTapeLaw d (J+1) μ) :=
    (measurePreserving_piFinSuccAbove (fun j => measuredDyadicStageLaw d j.val μ) i).symm
  rw [← he.integral_comp' (f := e) F]
  exact integral_prod_symm (F ∘ e) ((he.integrable_comp_emb e.measurableEmbedding).mpr hF)

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
private theorem measuredDyadicPrefix_insert {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (i : Fin (J+1)) (s s' : MeasuredDyadicStageInput X Y d i.val)
    (prev : (j : Fin J) → MeasuredDyadicStageInput X Y d (i.succAbove j).val) :
    measuredDyadicPrefix A (i.insertNth s prev) i.val = measuredDyadicPrefix A (i.insertNth s' prev) i.val := by
  apply measuredDyadicPrefix_agree_before
  intro j hj
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he))
  subst j
  simp only [Fin.insertNth_apply_succAbove]

set_option maxHeartbeats 700000 in
/-- The expected prefix risk contracts by using the still unused tape coordinate at each stage. -/
theorem measuredDyadicPrefixRisk_succ_le {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (hA : Measurable (fun q : LabeledSample X Y (menuCandidateSize (2*d)) × X => A q.1 q.2))
    (i : Fin (J+1)) (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (h : X → Y) (hh : Measurable h)
    (hStage : ∀ old : X → Finset Y, MeasurableSet {z : X × Y | z.2 ∈ old z.1} →
      (∫ b : LabeledSample X Y (menuStageBlockSize (2*d) i.val),
          measuredStageResidualRisk (menuStageBlockSize (2*d) i.val-1) μ (subsequencePredict A b) old
            (menuStageRate i.val) (menuStageThreshold i.val) h ∂Measure.pi (fun _ => μ)) ≤
          (∫ z, residualHit h old z ∂μ)/4 + 2*menuStageAccuracy i.val) :
    measuredDyadicPrefixRisk A (J+1) (i.val+1) μ h ≤
      measuredDyadicPrefixRisk A (J+1) i.val μ h / 4 + 2*menuStageAccuracy i.val := by
  let Tape := MeasuredDyadicTape X Y d (J+1)
  let Prev := (j : Fin J) → MeasuredDyadicStageInput X Y d (i.succAbove j).val
  let Stage := MeasuredDyadicStageInput X Y d i.val
  let V := measuredDyadicTapeLaw d (J+1) μ
  let U := measuredDyadicStageLaw d i.val μ
  let P : Measure Prev := Measure.pi (fun j => measuredDyadicStageLaw d (i.succAbove j).val μ)
  let F (k : ℕ) (tape : Tape) := ∫ z, residualHit h (measuredDyadicPrefix A tape k) z ∂μ
  have hBm (k : ℕ) : Measurable (F k) ∧ ∀ tape, |F k tape| ≤ 1 :=
    stageResidual_integral_bounded μ h hh _ (measurableMenuGraph_measuredDyadicPrefix A hA k)
  have hI (k : ℕ) : Integrable (F k) V := stageBound_integrable (hBm k).1 (hBm k).2
  let input₀ : Stage := Classical.choice (nonempty_of_isProbabilityMeasure U)
  let old (prev : Prev) := measuredDyadicPrefix A (i.insertNth input₀ prev) i.val
  let G (prev : Prev) := F i.val (i.insertNth input₀ prev)
  let Fnext (prev : Prev) (stage : Stage) := F (i.val+1) (i.insertNth stage prev)
  have hOld (prev : Prev) (stage : Stage) :
      measuredDyadicPrefix A (i.insertNth stage prev) i.val = old prev :=
    measuredDyadicPrefix_insert A i stage input₀ prev
  let e := (MeasurableEquiv.piFinSuccAbove (fun j : Fin (J+1) => MeasuredDyadicStageInput X Y d j.val) i).symm
  have hInsert : Measurable (fun z : Stage × Prev =>
      i.insertNth (α := fun j : Fin (J+1) => MeasuredDyadicStageInput X Y d j.val) z.1 z.2) :=
    e.measurable
  have hNextInt : Integrable (fun v => ∫ u, Fnext v u ∂U) P := by
    have H : Integrable (fun z : Stage × Prev => F (i.val+1) (i.insertNth z.1 z.2)) (U.prod P) :=
      stageBound_integrable ((hBm _).1.comp hInsert) (fun z => (hBm _).2 _)
    exact H.integral_prod_right
  have hG : Integrable G P := stageBound_integrable ((hBm _).1.comp
    (hInsert.comp ((measurable_const (a := input₀)).prodMk measurable_id))) (fun v => (hBm _).2 _)
  have hPoint (v : Prev) : (∫ u, Fnext v u ∂U) ≤ G v /4 + 2*menuStageAccuracy i.val := by
    let t0 : Tape := i.insertNth input₀ v
    have hm : Measurable (fun z : X × Y => (t0,z)) := measurable_const.prodMk measurable_id
    have ho : MeasurableSet {z : X × Y | z.2 ∈ old v z.1} :=
      (measurableMenuGraph_measuredDyadicPrefix A hA i.val).preimage hm
    have hStep := measuredDyadicStep_residual_le A hA i.val μ h hh (old v) ho (hStage _ ho)
    refine le_trans ?_ hStep
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [] with u
    apply integral_congr_ae
    filter_upwards [] with z
    apply congrArg (fun L : X → Finset Y => residualHit h L z)
    funext x
    rw [measuredDyadicPrefix_succ A _ i x, measuredDyadicNewMenu,Fin.insertNth_apply_same,hOld]
  have hOldMean : (∫ v, G v ∂P) = measuredDyadicPrefixRisk A (J+1) i.val μ h := by
    unfold measuredDyadicPrefixRisk
    rw [integral_dyadicTape_split μ i (F i.val) (hI i.val)]
    apply integral_congr_ae
    filter_upwards [] with v
    have he : (fun u : Stage => F i.val (i.insertNth u v)) = fun _ => G v := by
      funext u
      exact congrArg (fun L : X → Finset Y => ∫ z, residualHit h L z ∂μ) (hOld v u)
    rw [he,integral_const,probReal_univ,one_smul]
  have hNextMean : measuredDyadicPrefixRisk A (J+1) (i.val+1) μ h =
      ∫ v, (∫ u, Fnext v u ∂U) ∂P :=
    integral_dyadicTape_split μ i (F (i.val+1)) (hI _)
  rw [hNextMean,← hOldMean]
  have hSum : (∫ v, G v /4 + 2*menuStageAccuracy i.val ∂P) =
      (∫ v, G v ∂P) /4 + 2*menuStageAccuracy i.val := by
    rw [integral_add (f := fun v => G v /4) (g := fun _ => 2*menuStageAccuracy i.val)
      (hG.div_const 4) (integrable_const _),integral_div,integral_const,probReal_univ,one_smul]
  exact (integral_mono hNextInt ((hG.div_const 4).add (integrable_const _)) hPoint).trans_eq hSum

end
end LeanPapers.DirectSums.Risk
