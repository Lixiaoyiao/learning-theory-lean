import LeanPapers.DirectSums.Risk.MeasuredDyadicScheduleRisk
import LeanPapers.DirectSums.Risk.MeasurableMenuMoment

/-! The final Step 1 moment bounds for the distribution-free measurable menu schedule. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

omit [MeasurableEq Y] in
private theorem measuredDyadicPrefixRisk_zero_le {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (h : X → Y) :
    measuredDyadicPrefixRisk A J 0 μ h ≤ 1 := by
  unfold measuredDyadicPrefixRisk
  rw [show (fun tape : MeasuredDyadicTape X Y d J =>
    ∫ z, residualHit h (measuredDyadicPrefix A tape 0) z ∂μ) =
      fun _ => ∫ z, residualHit h (fun _ => ∅) z ∂μ by rfl]
  rw [integral_const,probReal_univ,one_smul]
  have hI := integral_mono_of_nonneg (μ := μ) (f := residualHit h (fun _ => ∅)) (g := fun _ => 1)
    (Filter.Eventually.of_forall (fun z => by unfold residualHit; split <;> norm_num))
    (integrable_const 1)
    (Filter.Eventually.of_forall (fun z => by unfold residualHit; split <;> norm_num))
  simpa only [integral_const,probReal_univ,one_smul] using hI

set_option maxHeartbeats 450000 in
/-- Simultaneous prefix decay for the concrete tape law and any comparator. -/
theorem measuredDyadicPrefixRisk_decay {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (hA : Measurable (fun q : LabeledSample X Y (menuCandidateSize (2*d)) × X => A q.1 q.2))
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (h : X → Y) (hh : Measurable h)
    (hStage : ∀ j, ∀ old : X → Finset Y, MeasurableSet {z : X × Y | z.2 ∈ old z.1} →
      (∫ b : LabeledSample X Y (menuStageBlockSize (2*d) j),
          measuredStageResidualRisk (menuStageBlockSize (2*d) j-1) μ (subsequencePredict A b) old
            (menuStageRate j) (menuStageThreshold j) h ∂Measure.pi (fun _ => μ)) ≤
          (∫ z, residualHit h old z ∂μ)/4 + 2*menuStageAccuracy j)
    (k : ℕ) (hk : k ≤ J) : measuredDyadicPrefixRisk A J k μ h ≤ 5*(1/2:ℝ)^k := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one]
    exact (measuredDyadicPrefixRisk_zero_le A μ h).trans (by norm_num)
  | succ k ih =>
    cases J with
    | zero => omega
    | succ J =>
      let j : Fin (J+1) := ⟨k,by omega⟩
      have hRec := measuredDyadicPrefixRisk_succ_le A hA j μ h hh (hStage k)
      have hOld := ih (by omega)
      have hNonneg : 0 ≤ (1/2:ℝ)^k := by positivity
      change measuredDyadicPrefixRisk A (J+1) (k+1) μ h ≤
        measuredDyadicPrefixRisk A (J+1) k μ h /4 + 2*menuStageAccuracy k at hRec
      unfold menuStageAccuracy at hRec
      rw [pow_succ] at hRec ⊢
      nlinarith only [hRec,hOld,hNonneg]

/-- At a query, the labels of the finite slots are the actual trained stage candidates. -/
def measuredDyadicExpertLabels {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (j : Fin J) (qx : MeasuredDyadicTape X Y d J × X)
    (i : SubsequenceIndex (menuStageBlockSize (2*d) j.val) (menuCandidateSize (2*d))) : Y :=
  subsequencePredict A (qx.1 j).1.1 i qx.2

omit [MeasurableEq Y] in
theorem measurable_measuredDyadicExpertLabels {d J : ℕ}
    (A : Learner X Y (menuCandidateSize (2*d)))
    (hA : Measurable (fun q : LabeledSample X Y (menuCandidateSize (2*d)) × X => A q.1 q.2))
    (j : Fin J) (i : SubsequenceIndex (menuStageBlockSize (2*d) j.val) (menuCandidateSize (2*d))) :
    Measurable (fun qx : MeasuredDyadicTape X Y d J × X => measuredDyadicExpertLabels A j qx i) := by
  have hm : Measurable (fun qx : MeasuredDyadicTape X Y d J × X => ((qx.1 j).1.1,qx.2)) :=
    (((measurable_fst.comp measurable_fst).comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
      measurable_snd)
  exact (measurable_subsequencePredict A hA i).comp hm

/-- Exact mass obtained by assigning each stage's share to its distinct retained labels
and assigning the remaining mass to the default label. -/
def measuredDyadicMenuMass {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (p : MeasuredDyadicTape X Y d J × (X × Y)) : ℝ :=
  dyadicMenuLabelMass default (measuredDyadicExpertLabels A) (measuredDyadicNewMenu A) p

theorem measuredDyadicPrefixRisk_prod_eq {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d)))
    (hA : Measurable (fun q : LabeledSample X Y (menuCandidateSize (2*d)) × X => A q.1 q.2))
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (h : X → Y) (hh : Measurable h)
    (k : ℕ) (hk : k ≤ J) :
    (∫ p : MeasuredDyadicTape X Y d J × (X × Y),
        residualHit h (stagePrefix (measuredDyadicNewMenu A p.1) k) p.2
      ∂(measuredDyadicTapeLaw d J μ).prod μ) = measuredDyadicPrefixRisk A J k μ h := by
  let P := (measuredDyadicTapeLaw d J μ).prod μ
  let F (p : MeasuredDyadicTape X Y d J × (X × Y)) := residualHit h (measuredDyadicPrefix A p.1 k) p.2
  have hCorrect : MeasurableSet {p : MeasuredDyadicTape X Y d J × (X × Y) | h p.2.1 = p.2.2} :=
    measurableSet_eq_fun (hh.comp (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd)
  have hM : Measurable F := by
    unfold F residualHit
    exact Measurable.ite (hCorrect.inter (measurableMenuGraph_measuredDyadicPrefix A hA k).compl)
      measurable_const measurable_const
  have hI : Integrable F P := Integrable.of_bound hM.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun p => by unfold F residualHit; split <;> norm_num))
  have heq : (fun p : MeasuredDyadicTape X Y d J × (X × Y) =>
      residualHit h (stagePrefix (measuredDyadicNewMenu A p.1) k) p.2) = F := by
    funext p
    rw [← measuredDyadicPrefix_eq_stagePrefix A p.1 k hk]
  rw [heq]
  exact integral_prod F hI

set_option maxHeartbeats 550000 in
/-- The distribution-free Step 1 menu learner supplies both (12) and (13) on its
actual independent stage tape, for every probability law and each comparator. -/
theorem exists_measuredDyadicMenu_bounds {H : Set (X → Y)} [Nonempty Y]
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {d : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) :
    ∃ A : Learner X Y (menuCandidateSize (2*d)),
      Measurable (fun q : LabeledSample X Y (menuCandidateSize (2*d)) × X => A q.1 q.2) ∧
      ∀ (J : ℕ) (default : Y) (μ : Measure (X × Y)), IsProbabilityMeasure μ → ∀ h ∈ H,
        Integrable (menuInverseHit (measuredDyadicMenuMass (J := J) A default) h)
          ((measuredDyadicTapeLaw d J μ).prod μ) ∧
        (∫ p : MeasuredDyadicTape X Y d J × (X × Y), menuOmittedHit (measuredDyadicMenuMass A default) h p
          ∂(measuredDyadicTapeLaw d J μ).prod μ) ≤ 5*(1/2:ℝ)^J ∧
        (∫ p : MeasuredDyadicTape X Y d J × (X × Y), menuInverseHit (measuredDyadicMenuMass A default) h p
          ∂(measuredDyadicTapeLaw d J μ).prod μ) ≤
          (1/2:ℝ)^(-(1/8:ℝ)) + 5*(1/4/64:ℝ)^(-(1/8:ℝ))/(1-(1/8:ℝ)^(-(1/8:ℝ))*(1/2)) := by
  obtain ⟨A,hA,hLearn⟩ := exists_measured_dyadic_oneInclusion_menuStage hH hMeas hCore hd hD
  refine ⟨A,hA,fun J default μ hμ h hh => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  apply dyadicWeightedMenu_bounds_of_prefix_decay _ default (measuredDyadicExpertLabels A)
    (measurable_measuredDyadicExpertLabels A hA)
    (measuredDyadicNewMenu A) (measurableMenuGraph_measuredDyadicNewMenu A hA)
    (fun j qx => measuredDyadicNewMenu_subset_labels A qx.1 j qx.2) (by norm_num) (by norm_num)
    (measuredDyadicNewMenu_width A) h (hMeas h hh)
  intro k hk
  rw [measuredDyadicPrefixRisk_prod_eq A hA μ h (hMeas h hh) k hk]
  exact measuredDyadicPrefixRisk_decay A hA μ h (hMeas h hh) (fun j => hLearn j μ hμ h hh) k hk

end
end LeanPapers.DirectSums.Risk
