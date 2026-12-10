import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleIidLower

/-! The single-task learner that recovers an identified circle target. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set MeasureTheory
open scoped ENNReal

noncomputable section

def identifies {n : ℕ} (xs : Fin (n+1) → Input) : Prop :=
  (∃ i, (xs i).1 = 1) ∨
  ∃ i j, (xs i).1 = 2 ∧ (xs j).1 = 2 ∧ (xs i).2 ≠ (xs j).2

local instance {n : ℕ} (xs : Fin (n+1) → Input) : Decidable (identifies xs) :=
  Classical.propDecidable _

theorem measurableSet_identifies (n : ℕ) :
    MeasurableSet {xs : Fin (n+1) → Input | identifies xs} := by
  have hfst (i : Fin (n+1)) : Measurable (fun xs : Fin (n+1) → Input => (xs i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  have hsnd (i : Fin (n+1)) : Measurable (fun xs : Fin (n+1) → Input => (xs i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  have hEq : {xs : Fin (n+1) → Input | identifies xs} =
      (⋃ i : Fin (n+1), {xs | (xs i).1 = 1}) ∪
      (⋃ i : Fin (n+1), ⋃ j : Fin (n+1),
        {xs | (xs i).1 = 2} ∩ ({xs | (xs j).1 = 2} ∩ {xs | (xs i).2 = (xs j).2}ᶜ)) := by
    ext xs
    simp [identifies]
  rw [hEq]
  exact (MeasurableSet.iUnion (fun i => measurableSet_eq_fun (hfst i) measurable_const)).union
    (MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j =>
      (measurableSet_eq_fun (hfst i) measurable_const).inter
      ((measurableSet_eq_fun (hfst j) measurable_const).inter
        (measurableSet_eq_fun (hsnd i) (hsnd j)).compl))))

private theorem identifies_target {n : ℕ} {T : Set G} {xs : Fin (n+1) → Input}
    (hx : identifies xs) {a b : Target T}
    (h : ∀ i, targetLabel a (xs i) = targetLabel b (xs i)) : a = b := by
  rcases hx with ⟨i,hi⟩ | ⟨i,j,hi,hj,hij⟩
  · apply markerLabel_injective
    simpa [targetLabel,hi] using h i
  · apply two_ordinary_values_identify hij
    · simpa [targetLabel,hi] using h i
    · simpa [targetLabel,hj] using h j

def recoveryPrediction {n : ℕ} (T : Set G) (S : Records n) (x : Input) : Label := by
  classical
  exact if identifies (fun i => (S i).1) then
    if h : ∃ t : Target T, ∀ i, targetLabel t (S i).1 = (S i).2 then
      targetLabel h.choose x
    else (0,0)
  else (0,0)

/-- The recovered target is correct on every test input whenever a marker
or two distinct circle inputs occur in the labeled sample. -/
theorem recoveryPrediction_labeled {n : ℕ} {T : Set G} (t : Target T)
    (xs : Fin (n+1) → Input) (x : Input) :
    recoveryPrediction T (fun i => (xs i,targetLabel t (xs i))) x =
      if identifies xs then targetLabel t x else (0,0) := by
  classical
  unfold recoveryPrediction
  dsimp only
  by_cases hx : identifies xs
  · have h : ∃ u : Target T, ∀ i, targetLabel u (xs i) = targetLabel t (xs i) := ⟨t,fun _ => rfl⟩
    rw [if_pos hx, dif_pos h,identifies_target hx h.choose_spec,if_pos hx]
  · simp only [if_neg hx]

private theorem lintegral_fallback_error (a : Weights) {T : Set G} (t : Target T) :
    (∫⁻ z, (if (0,0) = targetLabel t z then 0 else (1 : ℝ≥0∞)) ∂inputLaw a) = a.p+a.v := by
  classical
  let L (z : Input) : ℝ≥0∞ := if (0,0) = targetLabel t z then 0 else 1
  have hM : (0,0) ≠ markerLabel t := by
    cases t
    · exact fun he => (by decide : (0:Fin 4) ≠ 1) (congrArg Prod.fst he)
    · exact fun he => (by decide : (0:Fin 4) ≠ 2) (congrArg Prod.fst he)
  have hC (z : G) : (0,0) ≠ targetLabel t (ordinary z) :=
    fun he => (by decide : (0:Fin 4) ≠ 3) (congrArg Prod.fst he)
  change ∫⁻ z, L z ∂inputLaw a = _
  rw [inputLaw,lintegral_add_measure,lintegral_add_measure,lintegral_smul_measure,
    lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac,lintegral_dirac,
    ordinary_embedding.lintegral_map]
  have he : (∫⁻ z, L (ordinary z) ∂haar) = 1 := by
    simp only [L,if_neg (hC _),lintegral_const,one_mul]
    simp [haar]
  rw [he]
  simp [L,hM,smul_eq_mul]

/-- The completed iterated test loss is exactly the marker-plus-circle
mass on unrecoverable input samples and zero on the other samples. -/
theorem recoveryPrediction_testError (a : Weights) {n : ℕ} {T : Set G} (t : Target T)
    (xs : Fin (n+1) → Input) :
    iidTrainTestError a (IidRule.deterministic (recoveryPrediction T)) t xs =
      if identifies xs then 0 else a.p+a.v := by
  classical
  let L (z : Input) : ℝ≥0∞ :=
    if recoveryPrediction T (fun i => (xs i,targetLabel t (xs i))) z = targetLabel t z then 0 else 1
  have hMeas : Measurable L := by
    by_cases hx : identifies xs
    · have he : L = fun _ => 0 := by
        funext z
        simp [L,recoveryPrediction_labeled,hx]
      exact he.symm ▸ measurable_const
    · have he : L = fun z => if (0,0) = targetLabel t z then 0 else 1 := by
        funext z
        simp [L,recoveryPrediction_labeled,hx]
      rw [he]
      exact Measurable.ite (measurableSet_eq_fun measurable_const (targetLabel_measurable t))
        measurable_const measurable_const
  change (if AEMeasurable (L ∘ ordinary) haar then ∫⁻ z, L z ∂inputLaw a else 1) = _
  rw [if_pos (hMeas.comp ordinary_embedding.measurable).aemeasurable]
  by_cases hx : identifies xs
  · simp [L,recoveryPrediction_labeled,hx]
  · simpa only [L,recoveryPrediction_labeled,if_neg hx] using lintegral_fallback_error a t

theorem recoveryPrediction_admissible (a : Weights) (n : ℕ) (T : Set G) :
    IidAdmissible a T (IidRule.deterministic (n := n) (recoveryPrediction T)) := by
  classical
  intro t
  have he : iidTrainTestError a (IidRule.deterministic (recoveryPrediction T)) t =
      fun xs : Fin (n+1) → Input => if identifies xs then 0 else a.p+a.v :=
    funext (recoveryPrediction_testError a t)
  rw [he]
  exact (Measurable.ite (measurableSet_identifies n) measurable_const measurable_const).aemeasurable

end

end LeanPapers.DirectSums.Risk.StandardCircle

