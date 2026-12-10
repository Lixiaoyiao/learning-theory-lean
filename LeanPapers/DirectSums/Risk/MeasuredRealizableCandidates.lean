import LeanPapers.DirectSums.Risk.MeasurableRealizableOneInclusion
import Mathlib.Probability.ConditionalProbability

/-! Realizable learning on the restriction of a labeled law to correct observations. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- A restricted expectation is the residual mass times the conditional expectation. -/
theorem integral_indicator_eq_real_mul_cond {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {R : Set Z} (hR : MeasurableSet R) (f : Z → ℝ) :
    (∫ z, R.indicator f z ∂μ) = μ.real R * (∫ z, f z ∂cond μ R) := by
  rw [integral_indicator hR,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,measureReal_def,← mul_assoc,
    ← ENNReal.toReal_mul]
  by_cases hz : μ R = 0
  · rw [Measure.restrict_eq_zero.mpr hz]
    simp
  · rw [ENNReal.mul_inv_cancel hz (measure_ne_top _ _)]
    simp

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

/-- The test-first iid learner loss under a conditional joint law supported
on the graph of `h` is the realizable loss under its ordinary input marginal. -/
theorem iid_cond_loss_eq_graph {k : ℕ} (A : Learner X Y k)
    (hA : Measurable (fun q : LabeledSample X Y k × X => A q.1 q.2)) (h : X → Y) (hh : Measurable h)
    (μ : Measure (X×Y)) [IsProbabilityMeasure μ] {R : Set (X×Y)}
    (hR : MeasurableSet R) (hPositive : μ R ≠ 0) (hCorrect : ∀ z ∈ R, h z.1 = z.2) :
    (∫ s : Fin (k+1) → X×Y, error (A (Fin.tail s) (s 0).1) (s 0).2
      ∂Measure.pi (fun _ => cond μ R)) =
      ∫ x : Fin (k+1) → X, error (A (fun j => (x j.succ,h (x j.succ))) (x 0)) (h (x 0))
      ∂Measure.pi (fun _ => (cond μ R).map Prod.fst) := by
  let D := cond μ R
  letI : IsProbabilityMeasure D := cond_isProbabilityMeasure hPositive
  let Q := Measure.pi (fun _ : Fin (k+1) => D)
  have hSub : ∀ᵐ z ∂D, z ∈ R := by
    apply ae_iff.mpr
    change cond μ R Rᶜ = 0
    rw [cond_apply hR,Set.inter_compl_self,measure_empty,mul_zero]
  have hJoint : ∀ᵐ s ∂Q, ∀ i, s i ∈ R := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin (k+1) => D) i).quasiMeasurePreserving.ae hSub
  let F (x : Fin (k+1) → X) :=
    error (A (fun j => (x j.succ,h (x j.succ))) (x 0)) (h (x 0))
  have hF : Measurable F := by
    have hp : Measurable (fun x : Fin (k+1) → X => A (fun j => (x j.succ,h (x j.succ))) (x 0)) :=
      hA.comp ((measurable_pi_iff.mpr (fun j =>
        (measurable_pi_apply j.succ).prodMk (hh.comp (measurable_pi_apply j.succ)))).prodMk (measurable_pi_apply 0))
    exact Measurable.ite (measurableSet_eq_fun hp (hh.comp (measurable_pi_apply 0)))
      measurable_const measurable_const
  letI : IsProbabilityMeasure (D.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hP : MeasurePreserving (fun s : Fin (k+1) → X×Y => Prod.fst ∘ s) Q
      (Measure.pi (fun _ : Fin (k+1) => D.map Prod.fst)) :=
    measurePreserving_pi (fun _ => D) (fun _ => D.map Prod.fst) (fun _ => ⟨measurable_fst,rfl⟩)
  calc
    _ = ∫ s, F (Prod.fst ∘ s) ∂Q := by
      apply integral_congr_ae
      filter_upwards [hJoint] with s hs
      have he (i : Fin (k+1)) : ((s i).1,h (s i).1) = s i := Prod.ext rfl (hCorrect _ (hs i))
      have hz : (fun j : Fin k => ((s j.succ).1,h (s j.succ).1)) = Fin.tail s := funext fun j => he j.succ
      change error (A (Fin.tail s) (s 0).1) (s 0).2 =
        error (A (fun j => ((s j.succ).1,h (s j.succ).1)) (s 0).1) (h (s 0).1)
      rw [hz,hCorrect _ (hs 0)]
    _ = _ := by
      rw [← integral_map hP.measurable.aemeasurable hF.aestronglyMeasurable,hP.map_eq]

end LeanPapers.DirectSums.Risk
