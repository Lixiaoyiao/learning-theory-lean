import LeanPapers.DirectSums.Risk.MeasuredSlotHit
import LeanPapers.DirectSums.Risk.DeterministicMeasuredForward

/-! Transfer of measurable menu comparator moments to ordinary iid excess risk. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem integral_iid_sum_coordinates {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) (f : Z → ℝ) (hf : Integrable f μ) :
    (∫ z, ∑ i, f (z i) ∂Measure.pi (fun _ : Fin n => μ)) = (n : ℝ) * (∫ z, f z ∂μ) := by
  have hi (i : Fin n) : Integrable (fun z : Fin n → Z => f (z i)) (Measure.pi (fun _ : Fin n => μ)) :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable hf
  have he (i : Fin n) : (∫ z : Fin n → Z, f (z i) ∂Measure.pi (fun _ => μ)) = ∫ z, f z ∂μ := by
    let h := measurePreserving_eval (fun _ : Fin n => μ) i
    have hm : AEStronglyMeasurable f ((Measure.pi (fun _ : Fin n => μ)).map fun x => x i) :=
      h.map_eq.symm ▸ hf.aestronglyMeasurable
    rw [← integral_map h.measurable.aemeasurable hm,h.map_eq]
  rw [integral_finset_sum Finset.univ (fun i _ => hi i)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem integrable_of_unit {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ)
    (hf : Measurable f) (hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hb z).1] using (hb z).2))

variable {R X Y A : Type*} [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] [Fintype A]

/-- For one fixed menu setup, comparator omission and inverse-weight costs
are exactly the only terms lost when transferring ordered-pool regret to
average ordinary accuracy. -/
theorem measured_forward_error_le_comparator_add {n : ℕ} (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (f : X → Y) (hf : Measurable f)
    (labels : X → A → Y) (menu : X → Law A) (hl : ∀ a, Measurable (fun x => labels x a))
    (hp : ∀ a, Measurable (fun x => (menu x).mass a))
    (hInj : ∀ x, Set.InjOn (labels x) {a | 0 < (menu x).mass a})
    (score : LabeledSample X Y (n+1) → ℝ) (hs : Measurable score)
    (hScore : ∀ z, 0 ≤ score z ∧ score z ≤ (n : ℝ)+1)
    (γ ρ : ℝ) (hWeight : Integrable (fun z : X×Y => slotWeightedHit (labels z.1) (menu z.1) (f z.1) z.2) μ)
    (hRegret : ∀ z, (∑ i, retainedSlotHit γ (labels (z i).1) (menu (z i).1)
      (f (z i).1) (z i).2) - score z ≤ ρ) :
    1 - ((n : ℝ)+1)⁻¹*(∫ z, score z ∂Measure.pi (fun _ : Fin (n+1) => μ)) ≤
      (∫ z, error (f z.1) z.2 ∂μ) + ρ/((n : ℝ)+1) +
        (∫ z, slotOmittedHit (labels z.1) (menu z.1) (f z.1) z.2 ∂μ) +
          γ*(∫ z, slotWeightedHit (labels z.1) (menu z.1) (f z.1) z.2 ∂μ) := by
  let m := (n : ℝ)+1
  let σ := Measure.pi (fun _ : Fin (n+1) => μ)
  let e (z : X×Y) := error (f z.1) z.2
  let lossHit (z : X×Y) := 1 - e z
  let omitted (z : X×Y) := slotOmittedHit (labels z.1) (menu z.1) (f z.1) z.2
  let weighted (z : X×Y) := slotWeightedHit (labels z.1) (menu z.1) (f z.1) z.2
  have hm : 0 < m := by unfold m; positivity
  have hEqF : MeasurableSet {z : X×Y | f z.1 = z.2} :=
    measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
  have heM : Measurable e := Measurable.ite hEqF measurable_const measurable_const
  have he : Integrable e μ := integrable_of_unit μ e heM (fun z => ⟨error_nonneg _ _,error_le_one _ _⟩)
  have hHit : Integrable lossHit μ := (integrable_const (1 : ℝ)).sub he
  have hDecM : Measurable (fun z : X×Y => decodedMenuMass (labels z.1) (menu z.1) z.2) := by
    unfold decodedMenuMass
    exact Finset.measurable_sum Finset.univ (fun a _ => Measurable.ite
      (measurableSet_eq_fun ((hl a).comp measurable_fst) measurable_snd)
      ((hp a).comp measurable_fst) measurable_const)
  have hOM : Measurable omitted := Measurable.ite (hEqF.inter (measurableSet_eq_fun hDecM measurable_const))
    measurable_const measurable_const
  have hO : Integrable omitted μ := integrable_of_unit μ omitted hOM (fun z => by
    unfold omitted slotOmittedHit; split <;> norm_num)
  have hS : Integrable score σ := (integrable_const m).mono' hs.aestronglyMeasurable (ae_of_all σ (fun z => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hScore z).1] using (hScore z).2))
  have hIid (g : X×Y → ℝ) (hg : Integrable g μ) : Integrable (fun z => ∑ i : Fin (n+1), g (z i)) σ :=
    integrable_finset_sum Finset.univ (fun i _ =>
      (measurePreserving_eval (fun _ : Fin (n+1) => μ) i).integrable_comp_of_integrable hg)
  have hLHS := hIid lossHit hHit
  have hOI := hIid omitted hO
  have hWI := hIid weighted hWeight
  have hPoint (z : LabeledSample X Y (n+1)) :
      (∑ i, lossHit (z i)) ≤ score z + ρ + (∑ i, omitted (z i)) + γ*(∑ i, weighted (z i)) := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) =>
      comparatorHit_le_retainedSlotHit_add γ (labels (z i).1) (menu (z i).1) (hInj (z i).1) (f (z i).1) (z i).2)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hh
    change (∑ i, lossHit (z i)) ≤
      (∑ i, retainedSlotHit γ (labels (z i).1) (menu (z i).1) (f (z i).1) (z i).2) +
        (∑ i, omitted (z i)) + γ*(∑ i, weighted (z i)) at hh
    linarith only [hh,hRegret z]
  have hIntegral := integral_mono hLHS
    (((hS.add (integrable_const ρ)).add hOI).add (hWI.const_mul γ)) hPoint
  have hExpand : (∫ z, score z + ρ + (∑ i, omitted (z i)) + γ*(∑ i, weighted (z i)) ∂σ) =
      (∫ z, score z ∂σ) + ρ + m*(∫ z, omitted z ∂μ) + γ*(m*(∫ z, weighted z ∂μ)) := by
    calc
      _ = (((∫ z, score z ∂σ) + ∫ _ : LabeledSample X Y (n+1), ρ ∂σ) +
          ∫ z, ∑ i, omitted (z i) ∂σ) + ∫ z, γ*(∑ i, weighted (z i)) ∂σ := by
        have h1 : (∫ z, score z + ρ + (∑ i, omitted (z i)) + γ*(∑ i, weighted (z i)) ∂σ) =
            (∫ z, score z + ρ + (∑ i, omitted (z i)) ∂σ) + ∫ z, γ*(∑ i, weighted (z i)) ∂σ :=
          integral_add ((hS.add (integrable_const ρ)).add hOI) (hWI.const_mul γ)
        have h2 : (∫ z, score z + ρ + (∑ i, omitted (z i)) ∂σ) =
            (∫ z, score z + ρ ∂σ) + ∫ z, ∑ i, omitted (z i) ∂σ :=
          integral_add (hS.add (integrable_const ρ)) hOI
        have h3 : (∫ z, score z + ρ ∂σ) = (∫ z, score z ∂σ) +
            ∫ _ : LabeledSample X Y (n+1), ρ ∂σ := integral_add hS (integrable_const ρ)
        rw [h1,h2,h3]
      _ = _ := by
        rw [integral_const,probReal_univ,one_smul,integral_const_mul,
          integral_iid_sum_coordinates μ (n+1) omitted hO,
          integral_iid_sum_coordinates μ (n+1) weighted hWeight]
        simp only [m,Nat.cast_succ]
  have hLoss : (∫ z, lossHit z ∂μ) = 1 - ∫ z, e z ∂μ := by
    unfold lossHit
    rw [integral_sub (integrable_const _) he,integral_const,probReal_univ,one_smul]
  change (∫ z, ∑ i, lossHit (z i) ∂σ) ≤
    ∫ z, score z + ρ + (∑ i, omitted (z i)) + γ*(∑ i, weighted (z i)) ∂σ at hIntegral
  rw [integral_iid_sum_coordinates μ (n+1) lossHit hHit,hLoss,hExpand,Nat.cast_succ] at hIntegral
  change m*(1 - ∫ z, e z ∂μ) ≤ _ at hIntegral
  have hDiv := mul_le_mul_of_nonneg_left hIntegral (inv_nonneg.mpr hm.le)
  have hLeft : m⁻¹*(m*(1 - ∫ z, e z ∂μ)) = 1 - ∫ z, e z ∂μ := by
    rw [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul]
  have hRight : m⁻¹*((∫ z, score z ∂σ) + ρ + m*(∫ z, omitted z ∂μ) + γ*(m*(∫ z, weighted z ∂μ))) =
      m⁻¹*(∫ z, score z ∂σ) + ρ/m + (∫ z, omitted z ∂μ) + γ*(∫ z, weighted z ∂μ) := by
    field_simp [hm.ne']
  rw [hLeft,hRight] at hDiv
  change 1 - m⁻¹*(∫ z, score z ∂σ) ≤ _
  linarith only [hDiv]

/-- With precomputed measurable menus, the causal forward predictor and
reserve give a deterministic learner with the same two population menu
moment terms as in Appendix B. -/
theorem exists_measurable_deterministic_precomputedMenu_bound {H : Set (X → Y)}
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty A]
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f)
    {n : ℕ} (k : ℕ) (r : R) (default : Y) (γ ρ : ℝ) (hγ : 0 ≤ γ)
    (P : R → (Fin (n+1) → X) → (Fin (n+1) → Y) → Fin (n+1) → Law A)
    (labels : R → X → A → Y) (menu : R → X → Law A)
    (hP : ∀ i a, Measurable (fun q : R × ((Fin (n+1) → X) × (Fin (n+1) → Y)) =>
      (P q.1 q.2.1 q.2.2 i).mass a))
    (hl : ∀ a, Measurable (fun q : R × X => labels q.1 q.2 a))
    (hp : ∀ a, Measurable (fun q : R × X => (menu q.1 q.2).mass a))
    (hInj : ∀ x, Set.InjOn (labels r x) {a | 0 < (menu r x).mass a})
    (hC : ∀ r x y y' i, (∀ j < i, y j = y' j) → P r x y i = P r x y' i)
    (hRegret : ∀ f ∈ H, ∀ z : LabeledSample X Y (n+1),
      (∑ i, retainedSlotHit γ (labels r (z i).1) (menu r (z i).1) (f (z i).1) (z i).2) -
      (∑ i, decodedMenuMass (labels r (z i).1) (P r (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2) ≤ ρ) :
    ∃ A' : Learner X Y ((k+1)+n),
      Measurable (fun sx : LabeledSample X Y ((k+1)+n) × X => A' sx.1 sx.2) ∧
      ∀ (μ : Measure (X×Y)), IsProbabilityMeasure μ → ∀ ε κ : ℝ,
        (∀ f ∈ H,
          Integrable (fun z : X×Y => slotWeightedHit (labels r z.1) (menu r z.1) (f z.1) z.2) μ ∧
          (∫ z, slotOmittedHit (labels r z.1) (menu r z.1) (f z.1) z.2 ∂μ) ≤ ε ∧
          (∫ z, slotWeightedHit (labels r z.1) (menu r z.1) (f z.1) z.2 ∂μ) ≤ κ) →
        measuredAgnosticExcess H μ A' ≤ ρ/((n : ℝ)+1) + ε + γ*κ + 2/((k : ℝ)+1) := by
  let poolLabels (r : R) (x : Fin (n+1) → X) (i : Fin (n+1)) (a : A) := labels r (x i) a
  have hL (i : Fin (n+1)) (a : A) : Measurable (fun q : R × (Fin (n+1) → X) => poolLabels q.1 q.2 i a) :=
    (hl a).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  obtain ⟨D,hD,hRisk⟩ := exists_measurable_deterministic_forward_learner k r default P poolLabels hP hL hC
  refine ⟨D,hD,fun μ hμ ε κ hCov => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  let score (z : LabeledSample X Y (n+1)) := ∑ i,
    decodedMenuMass (labels r (z i).1) (P r (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2
  have hSM : Measurable score := by
    unfold score decodedMenuMass
    exact Finset.measurable_sum Finset.univ (fun i _ => Finset.measurable_sum Finset.univ (fun a _ =>
      Measurable.ite (measurableSet_eq_fun ((hl a).comp (measurable_const.prodMk
        (measurable_fst.comp (measurable_pi_apply i)))) (measurable_snd.comp (measurable_pi_apply i)))
        ((hP i a).comp (measurable_const.prodMk
          ((measurable_pi_iff.mpr (fun j => measurable_fst.comp (measurable_pi_apply j))).prodMk
           (measurable_pi_iff.mpr (fun j => measurable_snd.comp (measurable_pi_apply j)))))) measurable_const))
  have hSB (z : LabeledSample X Y (n+1)) : 0 ≤ score z ∧ score z ≤ (n : ℝ)+1 := by
    refine ⟨Finset.sum_nonneg (fun i _ => decodedMenuMass_nonneg _ _ _),?_⟩
    calc
      _ ≤ ∑ _i : Fin (n+1), (1 : ℝ) := Finset.sum_le_sum (fun i _ => decodedMenuMass_le_one _ _ _)
      _ = _ := by simp
  have hPointwise (f : X → Y) (hf : f ∈ H) :=
    measured_forward_error_le_comparator_add μ f (hMeas f hf) (labels r) (menu r)
      (fun a => (hl a).comp (measurable_const.prodMk measurable_id))
      (fun a => (hp a).comp (measurable_const.prodMk measurable_id)) hInj
      score hSM hSB γ ρ (hCov f hf).1 (hRegret f hf)
  have hBest : 1-((n : ℝ)+1)⁻¹*(∫ z, score z ∂Measure.pi (fun _ : Fin (n+1) => μ)) -
      (ρ/((n : ℝ)+1) + ε + γ*κ) ≤
        sInf ((fun f : X → Y => ∫ z, error (f z.1) z.2 ∂μ) '' H) := by
    apply le_csInf (hH.image _)
    rintro _ ⟨f,hf,rfl⟩
    have hh := (hCov f hf).2
    linarith only [hPointwise f hf,hh.1,mul_le_mul_of_nonneg_left hh.2 hγ]
  have h := hRisk μ hμ H
  change _ ≤ 1 - ((n : ℝ)+1)⁻¹ * (∫ z, score z ∂Measure.pi (fun _ : Fin (n+1) => μ)) - _ + _ at h
  linarith only [h,hBest]

end LeanPapers.DirectSums.Risk
