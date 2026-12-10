import LeanPapers.DirectSums.Risk.DeterministicTargetwiseRisk

/-! Deterministic direct-sum comparison obtained from randomized tensorization
and single-task strict-majority rounding. -/

open Set MeasureTheory
open scoped BigOperators Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk.FinitePrior

variable {Θ Z O Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSingletonClass Y]

private theorem dirac_product_success (r : ℕ) (y y' : Fin r → Y) :
    (Measure.dirac y).real {y'} = ∏ i, (Measure.dirac (y i)).real {y' i} := by
  simp only [dirac_real_singleton]
  by_cases h : ∀ i, y i = y' i
  · simp [funext h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [if_neg (fun he => hi (congrFun he i))]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem product_deterministicAchievable (r : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ]
    {obs : Z → Θ → O} {label : Z → Θ → Y} {a : ℝ} (ha : 0 ≤ a)
    (hA : a ∈ deterministicAchievable μ obs label) :
    a^r ∈ deterministicAchievable (Measure.pi (fun _ : Fin r => μ))
      (productPath r obs) (productPath r label) := by
  obtain ⟨d,hD,hAcc⟩ := hA
  let d' (z : Fin r → Z) (o : Fin r → O) : Fin r → Y := fun i => d (z i) (o i)
  let p (i : Θ) (z : Z) := (diracRule d z (obs z i)).real {label z i}
  have hp (t : Fin r → Θ) (z : Fin r → Z) :
      (diracRule d' z (productPath r obs z t)).real {productPath r label z t} =
        ∏ i, p (t i) (z i) := dirac_product_success r _ _
  refine ⟨d',⟨fun _ _ => inferInstance,fun t => ?_⟩,fun t => ?_⟩
  · simp_rw [hp]
    have he : (fun z : Fin r → Z => ∏ i, p (t i) (z i)) = ∏ i, fun z => p (t i) (z i) := by
      funext z
      rw [Finset.prod_apply]
    rw [he]
    exact Finset.aestronglyMeasurable_prod Finset.univ (fun i _ =>
      (hD.2 (t i)).comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin r => μ) i).quasiMeasurePreserving)
  · unfold targetAccuracy
    simp_rw [hp]
    rw [integral_fintype_prod_eq_prod]
    simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r))) (f := fun _ => a)
      (g := fun i => targetAccuracy μ obs label (diracRule d) (t i)) (fun _ _ => ha)
      (fun i _ => hAcc (t i)))

variable [Nonempty Θ]

omit [MeasurableSingletonClass Y] in
private theorem deterministicAchievable_bdd (μ : Measure Z) [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) (label : Z → Θ → Y) : BddAbove (deterministicAchievable μ obs label) :=
  (achievable_bdd μ obs label).mono (deterministicAchievable_subset μ obs label)

theorem deterministicTargetwiseRisk_product_le (r : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) {label : Z → Θ → Y} (hL : MeasurableAgreement label) :
    deterministicTargetwiseRisk (Measure.pi (fun _ : Fin r => μ)) (productPath r obs) (productPath r label) ≤
      min 1 ((r:ℝ)*deterministicTargetwiseRisk μ obs label) := by
  let P := Measure.pi (fun _ : Fin r => μ)
  let v := sSup (deterministicAchievable μ obs label)
  let w := sSup (deterministicAchievable P (productPath r obs) (productPath r label))
  have hV := deterministicAchievable_bdd μ obs label
  have hW := deterministicAchievable_bdd P (productPath r obs) (productPath r label)
  have hV0 := zero_deterministicAchievable μ obs hL
  have hBounds := deterministicTargetwiseRisk_nonneg_le_one μ obs hL
  change 0 ≤ 1-v ∧ 1-v ≤ 1 at hBounds
  have hv₁ : v ≤ 1 := by linarith [hBounds.1]
  have hw : v^r ≤ w := by
    by_contra! h
    let δ := (v^r-w)/((r:ℝ)+1)
    have hden : 0 < (r:ℝ)+1 := by positivity
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) hden
    obtain ⟨a,ha,hAv⟩ := exists_lt_of_lt_csSup ⟨0,hV0⟩ (sub_lt_self v hδ)
    let b := max 0 a
    have hb : 0 ≤ b := le_max_left _ _
    have hB : b ∈ deterministicAchievable μ obs label := by
      obtain ⟨d,hD,hAcc⟩ := ha
      exact ⟨d,hD,fun t => max_le (integral_nonneg (fun _ => measureReal_nonneg)) (hAcc t)⟩
    have hBv : b ≤ v := le_csSup hV hB
    have hBw : b^r ≤ w := le_csSup hW (product_deterministicAchievable r μ hb hB)
    have hGap := unit_pow_gap b v hb hBv hv₁ r
    have hδeq : δ*((r:ℝ)+1) = v^r-w := div_mul_cancel₀ _ hden.ne'
    have hMul := mul_le_mul_of_nonneg_left (show v-b ≤ δ by linarith [le_max_right 0 a])
      (show 0 ≤ (r:ℝ) by positivity)
    nlinarith
  have hv₀ : 0 ≤ v := le_csSup hV hV0
  have hGap := unit_pow_gap v 1 hv₀ hv₁ le_rfl r
  change 1-w ≤ min 1 ((r:ℝ)*(1-v))
  refine le_min ?_ (by simp only [one_pow] at hGap; linarith)
  exact (deterministicTargetwiseRisk_nonneg_le_one P (productPath r obs) (productAgreement r hL)).2

theorem deterministicTargetwiseRisk_le_twice_of_rounding (μ : Measure Z) [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) {label : Z → Θ → Y} (hL : MeasurableAgreement label)
    (hRound : ∀ a, 0 ≤ a → a < targetwiseMinimaxAccuracy μ obs label →
      2*a-1 ∈ deterministicAchievable μ obs label) :
    deterministicTargetwiseRisk μ obs label ≤ 2 * targetwiseMinimaxRisk μ obs label := by
  let w := sSup (deterministicAchievable μ obs label)
  let v := targetwiseMinimaxAccuracy μ obs label
  change 1-w ≤ 2*(1-v)
  by_contra! h
  have hLt : (w+1)/2 < v := by linarith
  obtain ⟨a,ha,hav⟩ := exists_between hLt
  have hW := deterministicAchievable_bdd μ obs label
  have hw0 : 0 ≤ w := le_csSup hW (zero_deterministicAchievable μ obs hL)
  have hAcc : 2*a-1 ≤ w := le_csSup hW (hRound a (by linarith) hav)
  linarith

private theorem one_sub_unit_pow_ge (r : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    (1/2:ℝ)*min 1 ((r:ℝ)*a) ≤ 1-(1-a)^r := by
  have hNon : 0 ≤ (1-a)^r := pow_nonneg (sub_nonneg.mpr ha₁) _
  have hBa : 1+(r:ℝ)*a ≤ (1+a)^r := one_add_mul_le_pow (show (-2:ℝ) ≤ a by linarith) r
  have hprod : (1-a)^r*(1+(r:ℝ)*a) ≤ 1 := by
    calc
      _ ≤ (1-a)^r*(1+a)^r := mul_le_mul_of_nonneg_left hBa hNon
      _ ≤ 1 := by
        rw [← mul_pow]
        have hh : (1-a)*(1+a) ≤ (1:ℝ) := by nlinarith [sq_nonneg a]
        exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr ha₁) (by linarith)) hh
  have hPos : 0 < 1+(r:ℝ)*a := by positivity
  have hRat : (1-a)^r ≤ 1/(1+(r:ℝ)*a) := (le_div_iff₀ hPos).mpr hprod
  have hLower : (1/2:ℝ)*min 1 ((r:ℝ)*a) ≤ 1-1/(1+(r:ℝ)*a) := by
    have hEq : 1-1/(1+(r:ℝ)*a) = ((r:ℝ)*a)/(1+(r:ℝ)*a) := by field_simp; ring
    rw [hEq,le_div_iff₀ hPos]
    by_cases h : (r:ℝ)*a ≤ 1
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg r) ha) (sub_nonneg.mpr h)]
    · rw [min_eq_left (le_of_not_ge h)]
      linarith
  linarith

/-- Two-sided deterministic direct-sum with universal constants. Only the
single-task risk needs deterministic rounding; the lower bound in the
product model follows from randomized tensorization. -/
theorem deterministicTargetwiseRisk_directSum (r : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ]
    {obs : Z → Θ → O} {label : Z → Θ → Y} (hO : MeasurableAgreement obs) (hL : MeasurableAgreement label)
    (hPrior : targetwiseMinimaxAccuracy μ obs label = sInf (finitePriorValues μ obs label))
    (hRound : deterministicTargetwiseRisk μ obs label ≤ 2*targetwiseMinimaxRisk μ obs label) :
    let e := deterministicTargetwiseRisk μ obs label
    let eᵣ := deterministicTargetwiseRisk (Measure.pi (fun _ : Fin r => μ)) (productPath r obs) (productPath r label)
    (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ eᵣ ∧ eᵣ ≤ min 1 ((r:ℝ)*e) := by
  refine ⟨?_,deterministicTargetwiseRisk_product_le r μ obs hL⟩
  let a := targetwiseMinimaxRisk μ obs label
  let e := deterministicTargetwiseRisk μ obs label
  have hDet := deterministicTargetwiseRisk_nonneg_le_one μ obs hL
  have ha : 0 ≤ a := by linarith [hDet.1]
  have ha₁ : a ≤ 1 := (targetwiseMinimaxRisk_le_deterministic μ obs hL).trans hDet.2
  have hMul : (r:ℝ)*e ≤ 2*((r:ℝ)*a) := by
    have h := mul_le_mul_of_nonneg_left hRound (show 0 ≤ (r:ℝ) by positivity)
    nlinarith
  have hMin : min 1 ((r:ℝ)*e) ≤ 2*min 1 ((r:ℝ)*a) := by
    by_cases h : (r:ℝ)*a ≤ 1
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hMul
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (by norm_num)
  have hPow := one_sub_unit_pow_ge r ha ha₁
  have hLower := targetwiseMinimaxRisk_le_deterministic (Measure.pi (fun _ : Fin r => μ))
    (productPath r obs) (productAgreement r hL)
  rw [targetwiseMinimaxRisk_power_of_finite_prior_identity r μ hO hL hPrior] at hLower
  change _ ≤ deterministicTargetwiseRisk (Measure.pi (fun _ : Fin r => μ)) (productPath r obs) (productPath r label)
  exact (by linarith : (1/4:ℝ)*min 1 ((r:ℝ)*e) ≤ 1-(1-a)^r).trans hLower

end LeanPapers.DirectSums.Risk.FinitePrior
