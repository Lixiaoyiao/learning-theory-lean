import LeanPapers.DirectSums.Risk.TargetwiseMinimaxTensorization

/-! Deterministic minimax in the targetwise completed model. -/

open Set MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section

namespace LeanPapers.DirectSums.Risk.FinitePrior

variable {Θ Z O Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSingletonClass Y]

abbrev diracRule (predict : Z → O → Y) (z : Z) (o : O) : Measure Y := Measure.dirac (predict z o)

def deterministicAchievable (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y) : Set ℝ :=
  {a | ∃ predict : Z → O → Y, Admissible μ obs label (diracRule predict) ∧
    ∀ t, a ≤ targetAccuracy μ obs label (diracRule predict) t}

def deterministicTargetwiseRisk (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y) : ℝ :=
  1 - sSup (deterministicAchievable μ obs label)

omit [MeasurableSingletonClass Y] in
theorem deterministicAchievable_subset (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y) :
    deterministicAchievable μ obs label ⊆ achievable μ obs label := by
  rintro a ⟨d,hd,ha⟩
  exact ⟨diracRule d,hd,ha⟩

variable [Nonempty Θ]

theorem zero_deterministicAchievable (μ : Measure Z) (obs : Z → Θ → O) {label : Z → Θ → Y}
    (hLabel : MeasurableAgreement label) : 0 ∈ deterministicAchievable μ obs label := by
  let t : Θ := Classical.choice ‹Nonempty Θ›
  refine ⟨fun z _ => label z t,⟨fun _ _ => inferInstance,fun i => ?_⟩,fun _ => ?_⟩
  · simp_rw [diracRule,dirac_real_singleton]
    exact (Measurable.ite (hLabel t i) measurable_const measurable_const).aestronglyMeasurable
  · exact integral_nonneg (fun _ => measureReal_nonneg)

theorem targetwiseMinimaxRisk_le_deterministic (μ : Measure Z) [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) {label : Z → Θ → Y} (hLabel : MeasurableAgreement label) :
    targetwiseMinimaxRisk μ obs label ≤ deterministicTargetwiseRisk μ obs label := by
  unfold targetwiseMinimaxRisk targetwiseMinimaxAccuracy deterministicTargetwiseRisk
  exact sub_le_sub_left (csSup_le_csSup (achievable_bdd μ obs label)
    ⟨0,zero_deterministicAchievable μ obs hLabel⟩ (deterministicAchievable_subset μ obs label)) 1

theorem deterministicTargetwiseRisk_nonneg_le_one (μ : Measure Z) [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) {label : Z → Θ → Y} (hLabel : MeasurableAgreement label) :
    0 ≤ deterministicTargetwiseRisk μ obs label ∧ deterministicTargetwiseRisk μ obs label ≤ 1 := by
  have h₀ := zero_deterministicAchievable μ obs hLabel
  have hOne a (ha : a ∈ deterministicAchievable μ obs label) : a ≤ 1 := by
    obtain ⟨d,hK,hAcc⟩ := ha
    let t := Classical.choice ‹Nonempty Θ›
    exact (hAcc t).trans (targetAccuracy_le_one μ hK t)
  have hSup₀ : 0 ≤ sSup (deterministicAchievable μ obs label) := le_csSup ⟨1,hOne⟩ h₀
  have hSup₁ : sSup (deterministicAchievable μ obs label) ≤ 1 := csSup_le ⟨0,h₀⟩ hOne
  unfold deterministicTargetwiseRisk
  constructor <;> linarith

omit [Nonempty Θ] in
/-- Passing from an a.e.-measurable deterministic correctness indicator and
a Lebesgue error bound to the real-valued minimax objective. -/
theorem deterministicAchievable_of_error_bound (μ : Measure Z) [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) (label : Z → Θ → Y) (d : Z → O → Y) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hM : ∀ i, AEMeasurable (fun z => if d z (obs z i) = label z i then (1:ℝ≥0∞) else 0) μ)
    (hErr : ∀ i, (∫⁻ z, (if d z (obs z i) = label z i then (0:ℝ≥0∞) else 1) ∂μ) ≤
      2*(1-ENNReal.ofReal a)) :
    2*a-1 ∈ deterministicAchievable μ obs label := by
  let g (i : Θ) (z : Z) := (diracRule d z (obs z i)).real {label z i}
  have hg (i : Θ) (z : Z) : g i z = if d z (obs z i) = label z i then 1 else 0 :=
    dirac_real_singleton _ _
  have hMeas (i : Θ) : AEStronglyMeasurable (g i) μ := by
    have hEq : g i = fun z => (if d z (obs z i) = label z i then (1:ℝ≥0∞) else 0).toReal := by
      funext z
      rw [hg]
      split_ifs <;> simp
    rw [hEq]
    exact (hM i).ennreal_toReal.aestronglyMeasurable
  refine ⟨d,⟨fun _ _ => inferInstance,hMeas⟩,fun i => ?_⟩
  have hRange (z : Z) : 0 ≤ g i z ∧ g i z ≤ 1 := by rw [hg]; split_ifs <;> norm_num
  have hInt := integrable_unit_bounded (hMeas i) hRange
  have hPoint (z : Z) : ENNReal.ofReal (1-g i z) =
      if d z (obs z i) = label z i then 0 else 1 := by rw [hg]; split_ifs <;> norm_num
  have hConv : ENNReal.ofReal (∫ z, 1-g i z ∂μ) =
      ∫⁻ z, (if d z (obs z i) = label z i then (0:ℝ≥0∞) else 1) ∂μ := calc
    _ = ∫⁻ z, ENNReal.ofReal (1-g i z) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal ((integrable_const (1:ℝ)).sub hInt)
        (ae_of_all μ (fun z => sub_nonneg.mpr (hRange z).2))
    _ = _ := lintegral_congr hPoint
  have h := (hConv.le.trans (hErr i))
  have hFin : 2*(1-ENNReal.ofReal a) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hReal := ENNReal.toReal_mono hFin h
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun z => sub_nonneg.mpr (hRange z).2)),
    ENNReal.toReal_mul,ENNReal.toReal_sub_of_le (by simpa using ENNReal.ofReal_le_ofReal ha₁)
      ENNReal.one_ne_top,ENNReal.toReal_ofReal ha] at hReal
  rw [integral_sub (integrable_const (1:ℝ)) hInt,integral_const,probReal_univ,one_smul] at hReal
  change 2*a-1 ≤ ∫ z, g i z ∂μ
  simp only [ENNReal.toReal_one,ENNReal.toReal_ofNat] at hReal
  linarith

end LeanPapers.DirectSums.Risk.FinitePrior
