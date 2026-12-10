import LeanPapers.DirectSums.Risk.ReserveOrbitIntegral
import Mathlib.Algebra.Ring.GeomSum

/-! The small loss paid when a measurable reserve is constant. -/

open MeasureTheory Set
open scoped Classical BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z]

theorem measurableSet_constantReserve (k : ℕ) :
    MeasurableSet {s : Fin k → Z | ConstantSample s} := by
  unfold ConstantSample
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)))

private theorem integral_off_diagonal_le (D : Measure Z) [IsProbabilityMeasure D]
    (a : Z) (l : Z → ℝ) (hl : l a = 0) (hB : ∀ z, 0 ≤ l z ∧ l z ≤ 1) :
    (∫ z, l z ∂D) ≤ 1-D.real {a} := by
  let u (z : Z) := if z = a then (1:ℝ) else 0
  have hMeas : Measurable u := Measurable.ite (MeasurableSet.singleton a) measurable_const measurable_const
  have hIn : Integrable u D := (integrable_const (1:ℝ)).mono' hMeas.aestronglyMeasurable
    (ae_of_all _ (fun z => by unfold u; split_ifs <;> norm_num))
  have hInt : (∫ z, u z ∂D) = D.real {a} := by
    change (∫ z, ({a} : Set Z).indicator (fun _ => (1:ℝ)) z ∂D) = _
    rw [integral_indicator_const _ (MeasurableSet.singleton a),smul_eq_mul,mul_one]
  have hP := integral_mono_of_nonneg (μ := D) (ae_of_all _ (fun z => (hB z).1))
    ((integrable_const (1:ℝ)).sub hIn) (ae_of_all D (fun z => show l z ≤ 1-u z from by
      by_cases hz : z = a
      · subst z
        simp [u,hl]
      · simpa [u,hz] using (hB z).2))
  simpa only [Pi.sub_apply,Pi.one_apply,integral_sub (integrable_const (1:ℝ)) hIn,
    integral_const,probReal_univ,one_smul,hInt] using hP

private theorem reserve_power_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    p^k*(1-p) ≤ 1/((k:ℝ)+1) := by
  have hSum : ((k:ℝ)+1)*p^k ≤ ∑ j ∈ Finset.range (k+1), p^j := by
    calc
      _ = ∑ _ ∈ Finset.range (k+1), p^k := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        pow_le_pow_of_le_one hp hp₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hProd := mul_le_mul_of_nonneg_right hSum (sub_nonneg.mpr hp₁)
  rw [geom_sum_mul_neg] at hProd
  exact (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by
    nlinarith only [hProd,pow_nonneg hp (k+1)])

/-- If the reserve is constant, predicting from its common item pays at
most `1/(k+1)` in expected loss. This includes arbitrary diffuse and mixed
laws. The loss must vanish when training and test items are identical. -/
theorem iid_constantReserve_loss_le (D : Measure Z) [IsProbabilityMeasure D]
    (k : ℕ) (l : Z × Z → ℝ) (hl : Measurable l)
    (hB : ∀ a z, 0 ≤ l (a,z) ∧ l (a,z) ≤ 1) (hDiag : ∀ a, l (a,a) = 0) :
    (∫ s : Fin (k+1) → Z, (if ConstantSample s then ∫ z, l (s 0,z) ∂D else 0)
      ∂Measure.pi (fun _ : Fin (k+1) => D)) ≤ 1/((k:ℝ)+1) := by
  let μ := Measure.pi (fun _ : Fin (k+1) => D)
  let τ := Measure.pi (fun _ : Fin k => D)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Z) 0
  let loss (a : Z) := ∫ z, l (a,z) ∂D
  have hlM : Measurable loss := (hl.stronglyMeasurable.integral_prod_right' (ν := D)).measurable
  have hLoss₀ (a : Z) : 0 ≤ loss a := integral_nonneg (fun z => (hB a z).1)
  have hLoss₁ (a : Z) : loss a ≤ 1-D.real {a} :=
    integral_off_diagonal_le D a _ (hDiag a) (hB a)
  let Cost (s : Fin (k+1) → Z) := if ConstantSample s then loss (s 0) else 0
  let G (a : Z × (Fin k → Z)) := if ∀ j, a.2 j = a.1 then loss a.1 else 0
  have hTrans (s : Fin (k+1) → Z) : G (e s) = Cost s := by
    have he : (∀ j : Fin k, s j.succ = s 0) ↔ ConstantSample s := by
      constructor
      · intro h i j
        have ha (i : Fin (k+1)) : s i = s 0 := Fin.cases rfl h i
        exact (ha i).trans (ha j).symm
      · intro h j
        exact h j.succ 0
    change (if (∀ j : Fin k, s j.succ = s 0) then loss (s 0) else 0) = _
    by_cases h : ConstantSample s <;> simp [Cost,he,h]
  have hGMeas : Measurable G := by
    have hE : MeasurableSet {a : Z × (Fin k → Z) | ∀ j, a.2 j = a.1} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter (fun j => measurableSet_eq_fun
        ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
    exact Measurable.ite hE (hlM.comp measurable_fst) measurable_const
  have hGInt : Integrable G (D.prod τ) := (integrable_const (1:ℝ)).mono'
    hGMeas.aestronglyMeasurable (ae_of_all _ (fun a => by
      dsimp [G]
      split_ifs
      · rw [abs_of_nonneg (hLoss₀ _)]
        linarith [hLoss₁ a.1, (measureReal_nonneg : 0 ≤ D.real {a.1})]
      · norm_num))
  let hMP : MeasurePreserving e μ (D.prod τ) := measurePreserving_piFinSuccAbove (fun _ => D) 0
  change ∫ s, Cost s ∂μ ≤ _
  simp_rw [← hTrans]
  rw [hMP.integral_comp e.measurableEmbedding G,integral_prod G hGInt]
  have hTail (a : Z) : (∫ z : Fin k → Z, G (a,z) ∂τ) = (D.real {a})^k * loss a := by
    let S : Set (Fin k → Z) := Set.pi Set.univ (fun _ => ({a} : Set Z))
    have hS : MeasurableSet S := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_singleton _)
    have hEq : (fun z : Fin k → Z => G (a,z)) = S.indicator (fun _ => loss a) := by
      funext z
      simp [G,S,Set.indicator]
    rw [hEq,integral_indicator_const _ hS,smul_eq_mul,measureReal_def,Measure.pi_pi,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,← measureReal_def]
  simp_rw [hTail]
  exact (integral_mono_of_nonneg (μ := D)
    (ae_of_all _ (fun a => mul_nonneg (pow_nonneg measureReal_nonneg _) (hLoss₀ a)))
    (integrable_const (1/((k:ℝ)+1))) (ae_of_all D (fun a =>
      (mul_le_mul_of_nonneg_left (hLoss₁ a) (pow_nonneg measureReal_nonneg _)).trans
        (reserve_power_le measureReal_nonneg measureReal_le_one k)))).trans_eq (by simp)

end LeanPapers.DirectSums.Risk
