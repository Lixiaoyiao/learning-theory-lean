import LeanPapers.DirectSums.Risk.CountablySupportedIterated
import LeanPapers.DirectSums.Risk.DeterministicDirectSumComparison

/-! Deterministic targetwise rules with test-first integration. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.FinitePrior

open CountablySupported

variable {I S X A Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]

def deterministicIteratedAchievable (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) : Set ℝ :=
  {a | ∃ d : S × X → A → Y, IteratedAdmissible μ D obs label (diracRule d) ∧
    ∀ t, a ≤ iteratedAccuracy μ D obs label (diracRule d) t}

def deterministicIteratedRisk (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) : ℝ :=
  1 - sSup (deterministicIteratedAchievable μ D obs label)

private theorem integral_unit_bounds {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ)
    (h : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : 0 ≤ (∫ z, f z ∂μ) ∧ (∫ z, f z ∂μ) ≤ 1 := by
  refine ⟨integral_nonneg (fun z => (h z).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_of_nonneg (μ := μ) (ae_of_all μ (fun z => (h z).1))
      (integrable_const (1 : ℝ)) (ae_of_all μ (fun z => (h z).2))

omit [MeasurableSingletonClass Y] in
theorem iteratedAccuracy_unit (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    {obs : S × X → I → A} {label : S × X → I → Y} {K : S × X → A → Measure Y}
    (hK : ∀ z a, IsProbabilityMeasure (K z a)) (t : I) :
    0 ≤ iteratedAccuracy μ D obs label K t ∧ iteratedAccuracy μ D obs label K t ≤ 1 := by
  exact integral_unit_bounds μ _ (fun s => integral_unit_bounds D _ (fun x => by
    letI := hK (s,x) (obs (s,x) t)
    exact ⟨measureReal_nonneg,measureReal_le_one⟩))

omit [MeasurableSingletonClass Y] in
theorem deterministicAchievable_subset_iterated (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) (label : S × X → I → Y) :
    deterministicAchievable (μ.prod D) obs label ⊆ deterministicIteratedAchievable μ D obs label := by
  rintro a ⟨d,hK,hAcc⟩
  have hInt (t : I) : Integrable (fun z => (diracRule d z (obs z t)).real {label z t}) (μ.prod D) := by
    apply integrable_unit_bounded (hK.2 t)
    intro z
    letI := hK.1 z (obs z t)
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  refine ⟨d,⟨hK.1,fun t => ⟨(hInt t).prod_right_ae.mono (fun _ hx => hx.aestronglyMeasurable),
    (hInt t).integral_prod_left.aestronglyMeasurable⟩⟩,fun t => ?_⟩
  exact (hAcc t).trans_eq (integral_prod _ (hInt t))

def splitProductPath (r : ℕ) {B : Type*} (f : S × X → I → B)
    (z : (Fin r → S) × (Fin r → X)) (t : Fin r → I) (i : Fin r) : B :=
  f (z.1 i,z.2 i) (t i)

private theorem dirac_product_success (r : ℕ) (y y' : Fin r → Y) :
    (Measure.dirac y).real {y'} = ∏ i, (Measure.dirac (y i)).real {y' i} := by
  simp only [dirac_real_singleton]
  by_cases h : ∀ i, y i = y' i
  · simp [funext h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [if_neg (fun he => hi (congrFun he i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- Independent coordinate rules remain admissible with two successive
integrations. The resulting target success is the product of the coordinate
success probabilities. -/
theorem product_deterministicIteratedAchievable (r : ℕ) (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    {obs : S × X → I → A} {label : S × X → I → Y} {a : ℝ} (ha : 0 ≤ a)
    (hA : a ∈ deterministicIteratedAchievable μ D obs label) :
    a^r ∈ deterministicIteratedAchievable (Measure.pi (fun _ : Fin r => μ))
      (Measure.pi (fun _ : Fin r => D)) (splitProductPath r obs) (splitProductPath r label) := by
  obtain ⟨d,hD,hAcc⟩ := hA
  let P := Measure.pi (fun _ : Fin r => μ)
  let Q := Measure.pi (fun _ : Fin r => D)
  let d' (z : (Fin r → S) × (Fin r → X)) (o : Fin r → A) : Fin r → Y :=
    fun i => d (z.1 i,z.2 i) (o i)
  let f (t : I) (s : S) (x : X) := (diracRule d (s,x) (obs (s,x) t)).real {label (s,x) t}
  have hp (t : Fin r → I) (s : Fin r → S) (x : Fin r → X) :
      (diracRule d' (s,x) (splitProductPath r obs (s,x) t)).real {splitProductPath r label (s,x) t} =
        ∏ i, f (t i) (s i) (x i) := dirac_product_success r _ _
  have hpInt (t : Fin r → I) (s : Fin r → S) :
      (∫ x, (diracRule d' (s,x) (splitProductPath r obs (s,x) t)).real
          {splitProductPath r label (s,x) t} ∂Q) = ∏ i, ∫ x, f (t i) (s i) x ∂D := by
    simp_rw [hp]
    exact integral_fintype_prod_eq_prod (fun i => f (t i) (s i))
  refine ⟨d',⟨fun _ _ => inferInstance,fun t => ⟨?_,?_⟩⟩,fun t => ?_⟩
  · have hRows : ∀ᵐ s ∂P, ∀ i : Fin r, AEStronglyMeasurable (f (t i) (s i)) D :=
      ae_all_iff.mpr (fun i => (measurePreserving_eval (fun _ : Fin r => μ) i).quasiMeasurePreserving.ae
        (hD.2 (t i)).1)
    filter_upwards [hRows] with s hs
    simp_rw [hp]
    have he : (fun x : Fin r → X => ∏ i, f (t i) (s i) (x i)) =
        ∏ i, fun x => f (t i) (s i) (x i) := by
      funext x
      rw [Finset.prod_apply]
    rw [he]
    exact Finset.aestronglyMeasurable_prod Finset.univ (fun i _ =>
      (hs i).comp_quasiMeasurePreserving (measurePreserving_eval (fun _ : Fin r => D) i).quasiMeasurePreserving)
  · change AEStronglyMeasurable (fun s => ∫ x,
      (diracRule d' (s,x) (splitProductPath r obs (s,x) t)).real
        {splitProductPath r label (s,x) t} ∂Q) P
    simp_rw [hpInt]
    have he : (fun s : Fin r → S => ∏ i, ∫ x, f (t i) (s i) x ∂D) =
        ∏ i, fun s => ∫ x, f (t i) (s i) x ∂D := by
      funext s
      rw [Finset.prod_apply]
    rw [he]
    exact Finset.aestronglyMeasurable_prod Finset.univ (fun i _ =>
      ((hD.2 (t i)).2).comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin r => μ) i).quasiMeasurePreserving)
  · change a^r ≤ ∫ s, ∫ x,
      (diracRule d' (s,x) (splitProductPath r obs (s,x) t)).real
        {splitProductPath r label (s,x) t} ∂Q ∂P
    simp_rw [hpInt]
    apply le_of_le_of_eq _ (integral_fintype_prod_eq_prod (μ := fun _ : Fin r => μ)
      (fun i s => ∫ x, f (t i) s x ∂D)).symm
    simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r))) (f := fun _ => a)
      (g := fun i => iteratedAccuracy μ D obs label (diracRule d) (t i)) (fun _ _ => ha)
      (fun i _ => hAcc (t i)))

variable [Nonempty I]

omit [MeasurableSingletonClass Y] in
private theorem iteratedAchievable_bdd (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) (label : S × X → I → Y) :
    BddAbove (iteratedAchievable μ D obs label) := by
  refine ⟨1,?_⟩
  rintro a ⟨K,hK,hAcc⟩
  let t := Classical.choice ‹Nonempty I›
  exact (hAcc t).trans (iteratedAccuracy_unit μ D hK.1 t).2

omit [MeasurableSingletonClass Y] [Nonempty I] in
private theorem deterministicIteratedAchievable_subset (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) :
    deterministicIteratedAchievable μ D obs label ⊆ iteratedAchievable μ D obs label := by
  rintro a ⟨d,hd,ha⟩
  exact ⟨diracRule d,hd,ha⟩

omit [MeasurableSingletonClass Y] in
theorem deterministicIteratedAchievable_bdd (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) (label : S × X → I → Y) :
    BddAbove (deterministicIteratedAchievable μ D obs label) :=
  (iteratedAchievable_bdd μ D obs label).mono (deterministicIteratedAchievable_subset μ D obs label)

theorem zero_deterministicIteratedAchievable (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) {label : S × X → I → Y} (hL : MeasurableAgreement label) :
    0 ∈ deterministicIteratedAchievable μ D obs label :=
  deterministicAchievable_subset_iterated μ D obs label (zero_deterministicAchievable _ obs hL)

theorem iteratedMinimaxRisk_le_deterministicIterated (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) {label : S × X → I → Y} (hL : MeasurableAgreement label) :
    iteratedMinimaxRisk μ D obs label ≤ deterministicIteratedRisk μ D obs label := by
  unfold iteratedMinimaxRisk iteratedMinimaxAccuracy deterministicIteratedRisk
  exact sub_le_sub_left (csSup_le_csSup (iteratedAchievable_bdd μ D obs label)
    ⟨0,zero_deterministicIteratedAchievable μ D obs hL⟩
    (deterministicIteratedAchievable_subset μ D obs label)) 1

theorem deterministicIteratedRisk_le_joint (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) {label : S × X → I → Y} (hL : MeasurableAgreement label) :
    deterministicIteratedRisk μ D obs label ≤ deterministicTargetwiseRisk (μ.prod D) obs label := by
  unfold deterministicTargetwiseRisk deterministicIteratedRisk
  exact sub_le_sub_left (csSup_le_csSup (deterministicIteratedAchievable_bdd μ D obs label)
    ⟨0,zero_deterministicAchievable _ obs hL⟩ (deterministicAchievable_subset_iterated μ D obs label)) 1

theorem deterministicIteratedRisk_product_le (r : ℕ) (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) {label : S × X → I → Y} (hL : MeasurableAgreement label) :
    deterministicIteratedRisk (Measure.pi (fun _ : Fin r => μ)) (Measure.pi (fun _ : Fin r => D))
      (splitProductPath r obs) (splitProductPath r label) ≤ min 1 ((r:ℝ)*deterministicIteratedRisk μ D obs label) := by
  let P := Measure.pi (fun _ : Fin r => μ)
  let Q := Measure.pi (fun _ : Fin r => D)
  let v := sSup (deterministicIteratedAchievable μ D obs label)
  let w := sSup (deterministicIteratedAchievable P Q (splitProductPath r obs) (splitProductPath r label))
  have hV := deterministicIteratedAchievable_bdd μ D obs label
  have hW := deterministicIteratedAchievable_bdd P Q (splitProductPath r obs) (splitProductPath r label)
  have hV0 := zero_deterministicIteratedAchievable μ D obs hL
  have hv₀ : 0 ≤ v := le_csSup hV hV0
  have hv₁ : v ≤ 1 := by
    apply csSup_le ⟨0,hV0⟩
    rintro a ⟨d,hD,hAcc⟩
    let t := Classical.choice ‹Nonempty I›
    exact (hAcc t).trans (iteratedAccuracy_unit μ D hD.1 t).2
  have hw : v^r ≤ w := by
    by_contra! h
    let δ := (v^r-w)/((r:ℝ)+1)
    have hden : 0 < (r:ℝ)+1 := by positivity
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) hden
    obtain ⟨a,ha,hAv⟩ := exists_lt_of_lt_csSup ⟨0,hV0⟩ (sub_lt_self v hδ)
    let b := max 0 a
    have hb : 0 ≤ b := le_max_left _ _
    have hB : b ∈ deterministicIteratedAchievable μ D obs label := by
      obtain ⟨d,hD,hAcc⟩ := ha
      exact ⟨d,hD,fun t => max_le (iteratedAccuracy_unit μ D hD.1 t).1 (hAcc t)⟩
    have hBv : b ≤ v := le_csSup hV hB
    have hBw : b^r ≤ w := le_csSup hW (product_deterministicIteratedAchievable r μ D hb hB)
    have hGap := unit_pow_gap b v hb hBv hv₁ r
    have hδeq : δ*((r:ℝ)+1) = v^r-w := div_mul_cancel₀ _ hden.ne'
    have hMul := mul_le_mul_of_nonneg_left (show v-b ≤ δ by linarith [le_max_right 0 a])
      (show 0 ≤ (r:ℝ) by positivity)
    nlinarith
  have hGap := unit_pow_gap v 1 hv₀ hv₁ le_rfl r
  have hw₀ := (pow_nonneg hv₀ r).trans hw
  change 1-w ≤ min 1 ((r:ℝ)*(1-v))
  exact le_min (by linarith) (by simp only [one_pow] at hGap; linarith)

end LeanPapers.DirectSums.Risk.FinitePrior
