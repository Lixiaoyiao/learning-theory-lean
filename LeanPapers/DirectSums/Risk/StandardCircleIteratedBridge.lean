import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleSeparation
import LeanPapers.DirectSums.Risk.IteratedDeterministicTransport
import LeanPapers.DirectSums.Risk.CountablySupportedIteratedIID

/-! Comparing the circle experiment with the test-first deterministic minimax model. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open FinitePrior CountablySupported
open scoped ENNReal Classical
noncomputable section

def binaryError {Y : Type*} (a b : Y) : ℝ≥0∞ :=
  if a=b then 0 else 1

theorem binaryError_le_one {Y : Type*} (a b : Y) : binaryError a b ≤ 1 := by
  unfold binaryError
  split <;> simp

theorem integral_unit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ 1 := by
  refine ⟨integral_nonneg (fun x => (h x).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_of_nonneg (μ := μ) (ae_of_all μ (fun x => (h x).1))
      (integrable_const (1 : ℝ)) (ae_of_all μ (fun x => (h x).2))

private theorem integrable_of_unit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf (ae_of_all μ fun x => by
    rw [Real.norm_of_nonneg (h x).1]
    exact (h x).2)

theorem binaryError_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (D : Measure X) [IsProbabilityMeasure D] (p y : X → Y)
    (h : AEStronglyMeasurable (fun x => (Measure.dirac (p x)).real {y x}) D) :
    AEMeasurable (fun x => binaryError (p x) (y x)) D ∧
      (∫⁻ x, binaryError (p x) (y x) ∂D).toReal =
        1-∫ x, (Measure.dirac (p x)).real {y x} ∂D := by
  let s (x : X) := (Measure.dirac (p x)).real {y x}
  have hu (x : X) : 0 ≤ s x ∧ s x ≤ 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have he (x : X) : ENNReal.ofReal (1-s x) = binaryError (p x) (y x) := by
    unfold s binaryError
    rw [dirac_real_singleton]
    by_cases hh : p x=y x <;> simp [hh]
  have hm : AEMeasurable (fun x => binaryError (p x) (y x)) D :=
    ((aemeasurable_const.sub h.aemeasurable).ennreal_ofReal).congr (ae_of_all D he)
  refine ⟨hm,?_⟩
  rw [← integral_toReal hm (ae_of_all _ (fun x => (binaryError_le_one (p x) (y x)).trans_lt ENNReal.one_lt_top))]
  simp_rw [← he, ENNReal.toReal_ofReal (sub_nonneg.mpr (hu _).2)]
  rw [integral_sub (integrable_const _) (integrable_of_unit D s h hu)]
  simp [s]

theorem outerError_integral {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (E : S → ℝ≥0∞) (s : S → ℝ)
    (hE : ∀ x, E x ≤ 1) (hS : ∀ x, 0 ≤ s x ∧ s x ≤ 1)
    (hm : AEStronglyMeasurable s μ) (he : (fun x => (E x).toReal) =ᵐ[μ] fun x => 1-s x) :
    AEMeasurable E μ ∧ (∫⁻ x, E x ∂μ).toReal = 1-∫ x, s x ∂μ := by
  have hA : AEMeasurable (fun x => (E x).toReal) μ :=
    (aemeasurable_const.sub hm.aemeasurable).congr he.symm
  have hM : AEMeasurable E μ := hA.ennreal_ofReal.congr (ae_of_all _ fun x =>
    ENNReal.ofReal_toReal ((hE x).trans_lt ENNReal.one_lt_top).ne)
  refine ⟨hM,?_⟩
  rw [← integral_toReal hM (ae_of_all _ fun x => (hE x).trans_lt ENNReal.one_lt_top),
    integral_congr_ae he,integral_sub (integrable_const _) (integrable_of_unit μ s hm hS)]
  simp

private theorem ordinaryMap_ac (a : Weights) : Measure.map ordinary haar ≪ inputLaw a := by
  have hLe : a.v • Measure.map ordinary haar ≤ inputLaw a := by
    unfold inputLaw
    exact Measure.le_add_left le_rfl
  intro s hs
  have hZero := (Measure.absolutelyContinuous_of_le hLe) hs
  rw [Measure.smul_apply,smul_eq_mul] at hZero
  exact (mul_eq_zero.mp hZero).resolve_left a.v_pos.ne'

private abbrev CircleRule (n : ℕ) := ((Fin (n+1) → Input) × Input) → (Fin (n+1) → Label) → Label

private def iidRuleOfIterated {n : ℕ} (d : CircleRule n) : IidRule n :=
  IidRule.deterministic (fun S x => d (fun j => (S j).1,x) (fun j => (S j).2))

/-- Genuine test-first deterministic rules satisfy the circle paper's outer
loss measurability condition, with exactly the same risk for each target. -/
theorem iidRuleOfIterated_bridge (a : Weights) {T : Set G} {n : ℕ} (d : CircleRule n)
    (hd : IteratedAdmissible (Measure.pi (fun _ : Fin (n+1) => inputLaw a)) (inputLaw a)
      (splitTraining (targetLabel (T := T))) (splitTest (targetLabel (T := T))) (diracRule d)) :
    IidAdmissible a T (iidRuleOfIterated d) ∧
      ∀ t : Target T, (iidRisk a (iidRuleOfIterated d) t).toReal =
        1-iteratedAccuracy (Measure.pi (fun _ : Fin (n+1) => inputLaw a)) (inputLaw a)
          (splitTraining targetLabel) (splitTest targetLabel) (diracRule d) t := by
  let μ := Measure.pi (fun _ : Fin (n+1) => inputLaw a)
  let D := inputLaw a
  have H (t : Target T) :
      AEMeasurable (iidTrainTestError a (iidRuleOfIterated d) t) μ ∧
        (iidRisk a (iidRuleOfIterated d) t).toReal =
          1-iteratedAccuracy μ D (splitTraining targetLabel) (splitTest targetLabel) (diracRule d) t := by
    let s (u : Fin (n+1) → Input) (x : Input) :=
      (Measure.dirac (d (u,x) (fun j => targetLabel t (u j)))).real {targetLabel t x}
    let E := iidTrainTestError a (iidRuleOfIterated d) t
    have hE (u) : E u ≤ 1 := by
      unfold E iidTrainTestError
      dsimp only
      split
      · exact (lintegral_mono (g := fun _ => 1)
          (fun x => (iidRuleOfIterated d).bounded _ x _)).trans_eq (by simp)
      · exact le_rfl
    have hs u : 0 ≤ ∫ x, s u x ∂D ∧ (∫ x, s u x ∂D) ≤ 1 :=
      integral_unit D (s u) (fun x => ⟨measureReal_nonneg,measureReal_le_one⟩)
    have he : (fun u => (E u).toReal) =ᵐ[μ] fun u => 1-∫ x, s u x ∂D := by
      filter_upwards [(hd.2 t).1] with u hu
      obtain ⟨hm,he⟩ := binaryError_integral D (fun x => d (u,x) (fun j => targetLabel t (u j)))
        (targetLabel t) hu
      have hComp := (hm.mono_ac (ordinaryMap_ac a)).comp_measurable ordinary_embedding.measurable
      have heq : (fun x => (iidRuleOfIterated d).loss (fun i => (u i,targetLabel t (u i))) x (targetLabel t x)) =
          (fun x => binaryError (d (u,x) (fun j => targetLabel t (u j))) (targetLabel t x)) := by
        funext x
        unfold iidRuleOfIterated IidRule.deterministic binaryError
        dsimp only
        split_ifs <;> rfl
      unfold E iidTrainTestError
      dsimp only
      rw [heq,if_pos hComp]
      exact he
    exact outerError_integral μ E (fun u => ∫ x, s u x ∂D) hE hs (hd.2 t).2 he
  exact ⟨fun t => (H t).1,fun t => (H t).2⟩

/-- One-task minimax in the same test-first model as the positive theorem. -/
def circleSingleIteratedRisk (a : Weights) (T : Set G) (n : ℕ) : ℝ :=
  deterministicIteratedRisk (Measure.pi (fun _ : Fin (n+1) => inputLaw a)) (inputLaw a)
    (splitTraining (targetLabel (T := T))) (splitTest (targetLabel (T := T)))

theorem circleSingleIteratedRisk_lower (a : Weights)
    (hGap : nullIdealUniformity haar < nullIdealCovering haar) :
    ∃ (T : Set G) (e : PrefixOrder T) (c : ℝ≥0∞), haar T ≠ 0 ∧
      (∀ t : T, haar (orderedPrefix e t) = 0) ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ n, (c*(((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n))).toReal ≤ circleSingleIteratedRisk a T n := by
  obtain ⟨T,e,c,hT,he,hc,hL⟩ := fixedMarginal_standardCircle_iid_lower a hGap
  let c' := min c 1
  refine ⟨T,e,c',hT,he,lt_min hc (by simp),min_le_right _ _,?_⟩
  intro n
  let μ := Measure.pi (fun _ : Fin (n+1) => inputLaw a)
  let D := inputLaw a
  let o := splitTraining (n := n+1) (targetLabel (T := T))
  let l := splitTest (n := n+1) (targetLabel (T := T))
  let v := (c'*(((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n))).toReal
  have hAgree : MeasurableAgreement l := fun t u =>
    measurableSet_eq_fun ((targetLabel_measurable t).comp measurable_snd)
      ((targetLabel_measurable u).comp measurable_snd)
  have h₀ := zero_deterministicIteratedAchievable μ D o hAgree
  have hSup : sSup (deterministicIteratedAchievable μ D o l) ≤ 1-v := by
    apply csSup_le ⟨0,h₀⟩
    rintro b ⟨d,hd,hAcc⟩
    obtain ⟨ha,heq⟩ := iidRuleOfIterated_bridge a d hd
    obtain ⟨t,ht⟩ := hL n (iidRuleOfIterated d) ha
    have hb : c'*(((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n)) ≤ iidRisk a (iidRuleOfIterated d) t :=
      (mul_le_mul_left (min_le_left _ _) _).trans ht
    have hf : iidRisk a (iidRuleOfIterated d) t ≠ ⊤ := by
      have hR : iidRisk a (iidRuleOfIterated d) t ≤ 1 := by
        unfold iidRisk
        apply (lintegral_mono (g := fun _ => 1) _).trans_eq (by simp)
        intro s
        unfold iidTrainTestError
        dsimp only
        split
        · exact (lintegral_mono (g := fun _ => 1)
            (fun x => (iidRuleOfIterated d).bounded _ x _)).trans_eq (by simp)
        · exact le_rfl
      exact (hR.trans_lt ENNReal.one_lt_top).ne
    have hbr : v ≤ (iidRisk a (iidRuleOfIterated d) t).toReal := ENNReal.toReal_mono hf hb
    rw [heq t] at hbr
    have hbt := hAcc t
    linarith only [hbt,hbr]
  change v ≤ 1-sSup (deterministicIteratedAchievable μ D o l)
  linarith only [hSup]

end
end LeanPapers.DirectSums.Risk.StandardCircle
