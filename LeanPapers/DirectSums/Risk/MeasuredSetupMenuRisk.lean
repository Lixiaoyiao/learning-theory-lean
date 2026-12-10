import LeanPapers.DirectSums.Risk.IndependentMenuRiskTransfer
import LeanPapers.DirectSums.Risk.IndependentMeasuredForward

/-! Combine the measured comparator moment transfer with finite setup
randomness and the independent deterministic reserve. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def seedPMF {E : Type*} [Fintype E] (seed : Law E) : PMF E :=
  PMF.ofFinset (fun a => ENNReal.ofReal (seed.mass a)) Finset.univ
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => seed.mass_nonneg a),seed.sum_mass,ENNReal.ofReal_one])
    (fun a ha => (ha (Finset.mem_univ a)).elim)

/-- The probability measure associated with a finite seed law. -/
def seedMeasure {E : Type*} [Fintype E] [MeasurableSpace E] (seed : Law E) : Measure E :=
  (seedPMF seed).toMeasure

instance seedMeasure_isProbability {E : Type*} [Fintype E] [MeasurableSpace E] (seed : Law E) :
    IsProbabilityMeasure (seedMeasure seed) := by unfold seedMeasure; infer_instance

theorem integral_seedMeasure_eq_expect {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (seed : Law E) (g : E → ℝ) :
    (∫ e, g e ∂seedMeasure seed) = seed.expect g := by
  rw [seedMeasure,(seedPMF seed).integral_eq_sum]
  unfold seedPMF Law.expect
  simp only [PMF.ofFinset_apply,ENNReal.toReal_ofReal (seed.mass_nonneg _),smul_eq_mul]

/-- Read a finite probability measure as a real-valued seed law. -/
def finiteMeasureSeed {E : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure E) [IsProbabilityMeasure μ] : Law E where
  mass e := μ.real {e}
  mass_nonneg _ := measureReal_nonneg
  sum_mass := by
    have he := integral_fintype (μ := μ) (f := fun _ : E => (1 : ℝ)) (.of_finite)
    simpa only [integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one] using he.symm

theorem seedMeasure_finiteMeasureSeed {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : Measure E) [IsProbabilityMeasure μ] :
    seedMeasure (finiteMeasureSeed μ) = μ := by
  apply Measure.ext_of_singleton
  intro e
  rw [seedMeasure,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  unfold seedPMF
  simp only [PMF.ofFinset_apply,finiteMeasureSeed,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable {X Y E A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableSingletonClass E]
    [MeasurableEq Y] [Fintype E] [Nonempty E] [Fintype A] [Nonempty A]

/-- Independent setup samples followed by a draw from the finite seed law. -/
def measuredMenuSetup (t : ℕ) (μ : Measure (X×Y)) (seed : Law E) :
    Measure (LabeledSample X Y t × E) := (Measure.pi (fun _ : Fin t => μ)).prod (seedMeasure seed)

instance measuredMenuSetup_isProbability (t : ℕ) (μ : Measure (X×Y)) [IsProbabilityMeasure μ]
    (seed : Law E) : IsProbabilityMeasure (measuredMenuSetup t μ seed) := by
  unfold measuredMenuSetup
  infer_instance

/-- The ordinary deterministic learner uses an independent menu setup and
an iid reserve. The menu block's expected omission and inverse-weight
moments enter the excess bound directly. -/
theorem exists_measurable_deterministic_independentMenu_bound {H : Set (X → Y)}
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f)
    {t n : ℕ} (k : ℕ) (seed : Law E) (default : Y) (γ ρ : ℝ) (hγ : 0 ≤ γ)
    (P : (LabeledSample X Y t × E) → (Fin (n+1) → X) → (Fin (n+1) → Y) → Fin (n+1) → Law A)
    (labels : (LabeledSample X Y t × E) → X → A → Y)
    (menu : (LabeledSample X Y t × E) → X → Law A)
    (hP : ∀ i a, Measurable (fun q : (LabeledSample X Y t × E) × ((Fin (n+1) → X) × (Fin (n+1) → Y)) =>
      (P q.1 q.2.1 q.2.2 i).mass a))
    (hl : ∀ a, Measurable (fun q : (LabeledSample X Y t × E) × X => labels q.1 q.2 a))
    (hp : ∀ a, Measurable (fun q : (LabeledSample X Y t × E) × X => (menu q.1 q.2).mass a))
    (hInj : ∀ r x, Set.InjOn (labels r x) {a | 0 < (menu r x).mass a})
    (hC : ∀ r x y y' i, (∀ j < i, y j = y' j) → P r x y i = P r x y' i)
    (hRegret : ∀ r f, f ∈ H → ∀ z : LabeledSample X Y (n+1),
      (∑ i, retainedSlotHit γ (labels r (z i).1) (menu r (z i).1) (f (z i).1) (z i).2) -
      (∑ i, decodedMenuMass (labels r (z i).1) (P r (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2) ≤ ρ) :
    ∃ A' : Learner X Y ((k+1)+(t+n)),
      Measurable (fun sx : LabeledSample X Y ((k+1)+(t+n)) × X => A' sx.1 sx.2) ∧
      ∀ (μ : Measure (X×Y)), IsProbabilityMeasure μ → ∀ ε κ : ℝ,
        (∀ f ∈ H,
          Integrable (fun q : (LabeledSample X Y t × E) × (X×Y) =>
            slotWeightedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2) ((measuredMenuSetup t μ seed).prod μ) ∧
          (∫ q, slotOmittedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2
            ∂(measuredMenuSetup t μ seed).prod μ) ≤ ε ∧
          (∫ q, slotWeightedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2
            ∂(measuredMenuSetup t μ seed).prod μ) ≤ κ) →
        measuredAgnosticExcess H μ A' ≤ ρ/((n : ℝ)+1) + ε + γ*κ + 2/((k : ℝ)+1) := by
  let R := LabeledSample X Y t × E
  let poolLabels (r : R) (x : Fin (n+1) → X) (i : Fin (n+1)) (a : A) := labels r (x i) a
  have hL (i : Fin (n+1)) (a : A) : Measurable (fun q : R × (Fin (n+1) → X) => poolLabels q.1 q.2 i a) :=
    (hl a).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  obtain ⟨D,hD,hRisk⟩ := exists_measurable_deterministic_forward_of_independent_setup k seed default P poolLabels hP hL hC
  refine ⟨D,hD,fun μ hμ ε κ hCov => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  let S := Measure.pi (fun _ : Fin t => μ)
  let σ := Measure.pi (fun _ : Fin (n+1) => μ)
  let ν := measuredMenuSetup t μ seed
  let score (r : R) (z : LabeledSample X Y (n+1)) := ∑ i,
    decodedMenuMass (labels r (z i).1) (P r (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2
  have hSM : Measurable (fun q : R × LabeledSample X Y (n+1) => score q.1 q.2) := by
    unfold score decodedMenuMass
    exact Finset.measurable_sum Finset.univ (fun i _ => Finset.measurable_sum Finset.univ (fun a _ =>
      Measurable.ite (measurableSet_eq_fun ((hl a).comp (measurable_fst.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))))
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))
        ((hP i a).comp (measurable_fst.prodMk
          (((measurable_pi_iff.mpr (fun j => measurable_fst.comp (measurable_pi_apply j))).prodMk
            (measurable_pi_iff.mpr (fun j => measurable_snd.comp (measurable_pi_apply j)))).comp measurable_snd)))
        measurable_const))
  have hSB (r : R) (z : LabeledSample X Y (n+1)) : 0 ≤ score r z ∧ score r z ≤ (n : ℝ)+1 := by
    refine ⟨Finset.sum_nonneg (fun i _ => decodedMenuMass_nonneg _ _ _),?_⟩
    calc
      _ ≤ ∑ _i : Fin (n+1), (1 : ℝ) := Finset.sum_le_sum (fun i _ => decodedMenuMass_le_one _ _ _)
      _ = _ := by simp
  have hInt : Integrable (fun q : R × LabeledSample X Y (n+1) => score q.1 q.2) (ν.prod σ) :=
    (integrable_const ((n : ℝ)+1)).mono' hSM.aestronglyMeasurable (ae_of_all _ (fun q => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hSB q.1 q.2).1] using (hSB q.1 q.2).2))
  let g (r : R) := ((n : ℝ)+1)⁻¹*(∫ z, score r z ∂σ)
  have hg : Integrable g (S.prod (seedMeasure seed)) := hInt.integral_prod_left.const_mul _
  have hAvg : (∫ r, g r ∂ν) = ∫ s, seed.expect (fun e => g (s,e)) ∂S := by
    change (∫ r, g r ∂S.prod (seedMeasure seed)) = _
    rw [integral_prod g hg]
    simp_rw [integral_seedMeasure_eq_expect seed]
  have hBest : 1-(∫ r, g r ∂ν) - (ρ/((n : ℝ)+1) + ε + γ*κ) ≤
      sInf ((fun f : X → Y => ∫ z, error (f z.1) z.2 ∂μ) '' H) := by
    apply le_csInf (hH.image _)
    rintro _ ⟨f,hf,rfl⟩
    have hh := hCov f hf
    have hPointwise := measured_forward_error_of_independent_menu_add ν μ f (hMeas f hf)
      labels menu hl hp hInj score hSM hSB γ ρ hh.1 (fun r => hRegret r f hf)
    change 1 - (∫ r, g r ∂ν) ≤ _ at hPointwise
    linarith only [hPointwise,hh.2.1,mul_le_mul_of_nonneg_left hh.2.2 hγ]
  have h := hRisk μ hμ H
  change _ ≤ 1 - (∫ s, seed.expect (fun e => g (s,e)) ∂S) - _ + _ at h
  rw [← hAvg] at h
  linarith only [h,hBest]

end LeanPapers.DirectSums.Risk
