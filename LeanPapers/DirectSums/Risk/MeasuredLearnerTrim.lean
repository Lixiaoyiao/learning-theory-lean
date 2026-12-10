import LeanPapers.DirectSums.Risk.CountableIIDMeasure
import LeanPapers.DirectSums.Risk.EmpiricalLawExtension

/-! Unused training examples and the unit bound for measured agnostic risk. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Ignore all training coordinates after the first `n` examples. -/
def trimLearner {n N : ℕ} (h : n ≤ N) (A : Learner X Y n) : Learner X Y N :=
  fun s => A (s ∘ Fin.castLE h)

theorem measurable_trimLearner {n N : ℕ} (h : n ≤ N) {A : Learner X Y n}
    (hA : Measurable (fun q : LabeledSample X Y n × X => A q.1 q.2)) :
    Measurable (fun q : LabeledSample X Y N × X => trimLearner h A q.1 q.2) := by
  have hArgs : Measurable (fun q : LabeledSample X Y N × X => (q.1 ∘ Fin.castLE h,q.2)) :=
    (measurable_pi_iff.mpr (fun i => (measurable_pi_apply (Fin.castLE h i)).comp measurable_fst)).prodMk measurable_snd
  exact hA.comp hArgs

/-- Ignoring excess training coordinates leaves the full iid expected
excess unchanged, with the first coordinate still reserved for testing. -/
theorem measuredAgnosticExcess_trimLearner [MeasurableEq Y] {n N : ℕ} (h : n ≤ N)
    (H : Set (X → Y)) (μ : Measure (X × Y)) [IsProbabilityMeasure μ] {A : Learner X Y n}
    (hA : Measurable (fun q : LabeledSample X Y n × X => A q.1 q.2)) :
    measuredAgnosticExcess H μ (trimLearner h A) = measuredAgnosticExcess H μ A := by
  let e : Fin (n+1) ↪ Fin (N+1) := Fin.castLEEmb (Nat.succ_le_succ h)
  let g (z : Fin (n+1) → X×Y) := error (A (Fin.tail z) (z 0).1) (z 0).2
  have hg : Measurable g := by
    have hArgs : Measurable (fun z : Fin (n+1) → X×Y => (Fin.tail z,(z 0).1)) :=
      (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ)).prodMk
        (measurable_fst.comp (measurable_pi_apply 0))
    exact Measurable.ite (measurableSet_eq_fun (hA.comp hArgs)
      (measurable_snd.comp (measurable_pi_apply 0))) measurable_const measurable_const
  have hP := iid_measurePreserving_precompose_of_injective μ e.injective
  have hInt : (∫ z : Fin (N+1) → X×Y, g (fun i => z (e i)) ∂Measure.pi (fun _ => μ)) =
      ∫ z, g z ∂Measure.pi (fun _ : Fin (n+1) => μ) := by
    rw [← integral_map hP.measurable.aemeasurable hg.aestronglyMeasurable,hP.map_eq]
  have hPoint (z : Fin (N+1) → X×Y) : error (trimLearner h A (Fin.tail z) (z 0).1) (z 0).2 =
      g (fun i => z (e i)) := by
    have hTail : Fin.tail (fun i => z (e i)) = Fin.tail z ∘ Fin.castLE h := by
      funext j
      exact congrArg z (Fin.ext rfl)
    change error (A (Fin.tail z ∘ Fin.castLE h) (z 0).1) (z 0).2 =
      error (A (Fin.tail (fun i => z (e i))) (z (e 0)).1) (z (e 0)).2
    have hZero : e 0 = 0 := Fin.ext rfl
    rw [hTail,hZero]
  unfold measuredAgnosticExcess
  simp_rw [hPoint]
  exact congrArg (fun a => a - sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H)) hInt

/-- Expected agnostic excess with bounded 0–1 loss is at most one. -/
theorem measuredAgnosticExcess_le_one {n : ℕ} (H : Set (X → Y))
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (A : Learner X Y n) :
    measuredAgnosticExcess H μ A ≤ 1 := by
  have hPop : 0 ≤ sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H) := by
    apply Real.sInf_nonneg
    rintro _ ⟨f,_,rfl⟩
    exact integral_nonneg (fun _ => error_nonneg _ _)
  have hLoss : (∫ z : Fin (n+1) → X×Y, error (A (Fin.tail z) (z 0).1) (z 0).2
      ∂Measure.pi (fun _ => μ)) ≤ 1 := by
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono_of_nonneg
      (μ := Measure.pi (fun _ : Fin (n+1) => μ)) (ae_of_all _ (fun z => error_nonneg (A (Fin.tail z) (z 0).1) (z 0).2))
      (integrable_const (1:ℝ)) (ae_of_all _ (fun z => error_le_one (A (Fin.tail z) (z 0).1) (z 0).2))
  exact (sub_le_self _ hPop).trans hLoss

end LeanPapers.DirectSums.Risk
