import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import LeanPapers.DirectSums.Risk.EmpiricalIndexCollision

/-! Transfer of fixed bounded measurable statistics from empirical laws
to arbitrary iid probability laws. -/

open MeasureTheory Set
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

theorem iid_measurePreserving_precompose_of_injective
    {Z I J : Type*} [MeasurableSpace Z] [Fintype I] [Fintype J]
    (μ : Measure Z) [IsProbabilityMeasure μ] {a : I → J} (ha : Function.Injective a) :
    MeasurePreserving (fun (q : J → Z) i => q (a i))
      (Measure.pi (fun _ : J => μ)) (Measure.pi (fun _ : I => μ)) := by
  let E := Equiv.ofInjective a ha
  let B := Set.range a
  letI : Fintype ↥B := Subtype.fintype (fun j => j ∈ B)
  let hSplit := measurePreserving_piEquivPiSubtypeProd (fun _ : J => μ) (fun j => j ∈ B)
  have hFirst : MeasurePreserving (Prod.fst : ((B → Z) × ((Bᶜ : Set J) → Z)) → (B → Z))
      ((Measure.pi (fun _ : B => μ)).prod (Measure.pi (fun _ : (Bᶜ : Set J) => μ)))
      (Measure.pi (fun _ : B => μ)) := measurePreserving_fst
  let hReindex := measurePreserving_piCongrLeft (fun _ : I => μ) E.symm
  convert hReindex.comp (hFirst.comp hSplit) using 1
  funext q i
  change q (a i) = MeasurableEquiv.piCongrLeft (fun _ : I => Z) E.symm (fun j : ↥B => q j) i
  calc
    _ = MeasurableEquiv.piCongrLeft (fun _ : I => Z) E.symm (fun j : ↥B => q j) (E.symm (E i)) :=
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => Z) E.symm
        (fun j : ↥B => q j) (E i)).symm
    _ = _ := by rw [E.symm_apply_apply]

private theorem integral_precompose_preserving {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {μ : Measure Z} {ν : Measure W} {u : Z → W} (h : MeasurePreserving u μ ν)
    (f : W → ℝ) (hf : Measurable f) :
    (∫ z, f (u z) ∂μ) = ∫ w, f w ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq]

private theorem integral_bounded_unit {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : 0 ≤ (∫ z, f z ∂μ) ∧ (∫ z, f z ∂μ) ≤ 1 := by
  refine ⟨integral_nonneg (fun z => (hf z).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_of_nonneg (μ := μ) (ae_of_all μ (fun z => (hf z).1))
      (integrable_const (1 : ℝ)) (ae_of_all μ (fun z => (hf z).2))

private theorem integrable_bounded_unit {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ)
    (hm : Measurable f) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf z).1] using (hf z).2))

abbrev uniformIndexLaw (M : ℕ) : Measure (Fin (M+1)) :=
  (PMF.uniformOfFintype (Fin (M+1))).toMeasure

private theorem empirical_integral_factor {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (M : ℕ)
    (g : Z → ℝ) (hg : Measurable g) (hgb : ∀ z, 0 ≤ g z ∧ g z ≤ 1) :
    (∫ q : Fin (M+1) → Z, ∫ i, g (q i) ∂uniformIndexLaw M ∂Measure.pi (fun _ => μ)) = ∫ z, g z ∂μ := by
  let P := Measure.pi (fun _ : Fin (M+1) => μ)
  let Q := uniformIndexLaw M
  let F (p : (Fin (M+1) → Z) × Fin (M+1)) := g (p.1 p.2)
  have hM : Measurable F := measurable_from_prod_countable_left (fun i => hg.comp (measurable_pi_apply i))
  have hInt := integrable_bounded_unit (P.prod Q) F hM (fun p => hgb (p.1 p.2))
  calc
    _ = ∫ i, ∫ q, g (q i) ∂P ∂Q := (integral_prod F hInt).symm.trans (integral_prod_symm F hInt)
    _ = _ := by
      have heq : (fun i => ∫ q, g (q i) ∂P) = fun _ : Fin (M+1) => ∫ z, g z ∂μ :=
        funext (fun i => integral_precompose_preserving
          (measurePreserving_eval (fun _ : Fin (M+1) => μ) i) g hg)
      rw [heq,integral_const,probReal_univ,one_smul]

/-- Distinct resampling indices recover the original iid law. -/
private theorem iid_integral_le_of_empirical_mean {Z : Type*} [MeasurableSpace Z]
    {k : ℕ} (f : (Fin k → Z) → ℝ) (hf : Measurable f)
    (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (b : ℝ) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hUpper : ∀ M : ℕ,
      (∫ q : Fin (M+1) → Z, ∫ e : Fin k → Fin (M+1), f (q ∘ e)
        ∂Measure.pi (fun _ => uniformIndexLaw M) ∂Measure.pi (fun _ => μ)) ≤ b) :
    (∫ z, f z ∂Measure.pi (fun _ : Fin k => μ)) ≤ b := by
  let a := ∫ z, f z ∂Measure.pi (fun _ : Fin k => μ)
  have ha : 0 ≤ a ∧ a ≤ 1 := integral_bounded_unit _ f hfb
  have hb (M : ℕ) : (1 - (k : ℝ)^2 / (M+1 : ℕ))*a ≤ b := by
    let P := Measure.pi (fun _ : Fin (M+1) => μ)
    let U := uniformIndexLaw M
    let Q := Measure.pi (fun _ : Fin k => U)
    let F (p : (Fin (M+1) → Z) × (Fin k → Fin (M+1))) := f (p.1 ∘ p.2)
    have hFM : Measurable F := by
      apply measurable_from_prod_countable_left
      intro e
      exact hf.comp (measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i)))
    have hInt := integrable_bounded_unit (P.prod Q) F hFM (fun p => hfb (p.1 ∘ p.2))
    let good : Set (Fin k → Fin (M+1)) := {e | Function.Injective e}
    have hGood : MeasurableSet good := (Set.to_countable good).measurableSet
    have hLower : Q.real good*a ≤ ∫ e, ∫ q, f (q ∘ e) ∂P ∂Q := by
      have hPt (e : Fin k → Fin (M+1)) : good.indicator (fun _ => a) e ≤ ∫ q, f (q ∘ e) ∂P := by
        by_cases he : e ∈ good
        · rw [Set.indicator_of_mem he]
          exact (integral_precompose_preserving (iid_measurePreserving_precompose_of_injective μ he) f hf).symm.le
        · rw [Set.indicator_of_notMem he]
          exact integral_nonneg (fun q => (hfb (q ∘ e)).1)
      have h := integral_mono_of_nonneg (ae_of_all Q (fun e => Set.indicator_nonneg (fun _ _ => ha.1) e))
        hInt.integral_prod_right (ae_of_all Q hPt)
      rwa [integral_indicator hGood,setIntegral_const,smul_eq_mul] at h
    have hSwap : (∫ q, ∫ e, f (q ∘ e) ∂Q ∂P) = ∫ e, ∫ q, f (q ∘ e) ∂P ∂Q :=
      (integral_prod F hInt).symm.trans (integral_prod_symm F hInt)
    exact (mul_le_mul_of_nonneg_right (iid_uniform_fin_injective_mass_lower k M) ha.1).trans
      (hLower.trans (hSwap.symm.le.trans (hUpper M)))
  by_contra! h
  have hPos : 0 < a-b := sub_pos.mpr h
  obtain ⟨M,hM⟩ := exists_nat_gt ((k : ℝ)^2/(a-b))
  have hM' : (k : ℝ)^2/(a-b) < (M+1 : ℕ) := hM.trans (by exact_mod_cast Nat.lt_succ_self M)
  have hDen : 0 < ((M+1 : ℕ) : ℝ) := by positivity
  have hE : (k : ℝ)^2 / (M+1 : ℕ) < a-b := by
    apply (div_lt_iff₀ hDen).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hPos).mp hM'
  have hNon : 0 ≤ (k : ℝ)^2 / (M+1 : ℕ) := by positivity
  nlinarith only [hb M,hE,mul_nonneg hNon (sub_nonneg.mpr ha.2)]

/-- A uniform upper bound for almost every empirical resampling law is
an upper bound for the original iid law. -/
theorem iid_integral_le_of_ae_empirical {Z : Type*} [MeasurableSpace Z]
    {k : ℕ} (f : (Fin k → Z) → ℝ) (hf : Measurable f)
    (hfb : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (C : ℝ) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hEmp : ∀ M : ℕ, ∀ᵐ q : Fin (M+1) → Z ∂Measure.pi (fun _ => μ),
      (∫ e : Fin k → Fin (M+1), f (q ∘ e) ∂Measure.pi (fun _ => uniformIndexLaw M)) ≤ C) :
    (∫ q, f q ∂Measure.pi (fun _ : Fin k => μ)) ≤ C := by
  apply iid_integral_le_of_empirical_mean f hf hfb C μ
  intro M
  let P := Measure.pi (fun _ : Fin (M+1) => μ)
  let Q := Measure.pi (fun _ : Fin k => uniformIndexLaw M)
  let F (p : (Fin (M+1) → Z) × (Fin k → Fin (M+1))) := f (p.1 ∘ p.2)
  have hFM : Measurable F := measurable_from_prod_countable_left (fun e =>
    hf.comp (measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i))))
  have hInt := integrable_bounded_unit (P.prod Q) F hFM (fun p => hfb (p.1 ∘ p.2))
  have h := integral_mono_ae hInt.integral_prod_left (integrable_const C) (hEmp M)
  simpa only [integral_const,probReal_univ,one_smul] using h

/-- For one fixed measurable bounded statistic and comparator, a uniform
expectation inequality on finite-support laws extends to every iid law. -/
theorem iid_integral_le_of_finiteSupport {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {k : ℕ} (f : (Fin k → Z) → ℝ) (g : Z → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (hgb : ∀ z, 0 ≤ g z ∧ g z ≤ 1) (C : ℝ)
    (hFinite : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∃ S : Set Z, S.Finite ∧ ν Sᶜ = 0) →
        (∫ z, f z ∂Measure.pi (fun _ : Fin k => ν)) ≤ (∫ z, g z ∂ν) + C)
    (μ : Measure Z) [IsProbabilityMeasure μ] :
    (∫ z, f z ∂Measure.pi (fun _ : Fin k => μ)) ≤ (∫ z, g z ∂μ) + C := by
  apply iid_integral_le_of_empirical_mean f hf hfb _ μ
  intro M
  let P := Measure.pi (fun _ : Fin (M+1) => μ)
  let U := uniformIndexLaw M
  let Q := Measure.pi (fun _ : Fin k => U)
  let F (p : (Fin (M+1) → Z) × (Fin k → Fin (M+1))) := f (p.1 ∘ p.2)
  have hFM : Measurable F := measurable_from_prod_countable_left (fun e =>
    hf.comp (measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i))))
  have hInt := integrable_bounded_unit (P.prod Q) F hFM (fun p => hfb (p.1 ∘ p.2))
  have hG (q : Fin (M+1) → Z) :
      (∫ e : Fin k → Fin (M+1), f (q ∘ e) ∂Q) ≤ (∫ i, g (q i) ∂U) + C := by
    let ν := U.map q
    have hq := measurable_of_countable q
    have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hq.aemeasurable
    have hSupp : ν (Set.range q)ᶜ = 0 := by
      rw [Measure.map_apply hq (Set.finite_range q).measurableSet.compl]
      simp only [Set.preimage_compl,Set.preimage_range,Set.compl_univ,measure_empty]
    have hPmap : Measure.map (fun (e : Fin k → Fin (M+1)) => q ∘ e) Q =
        Measure.pi (fun _ : Fin k => ν) := Measure.pi_map_pi (fun _ => hq.aemeasurable)
    have hP : MeasurePreserving (fun (e : Fin k → Fin (M+1)) => q ∘ e) Q
        (Measure.pi (fun _ : Fin k => ν)) :=
      ⟨measurable_pi_iff.mpr (fun i => hq.comp (measurable_pi_apply i)),hPmap⟩
    rw [integral_precompose_preserving hP f hf,
      integral_precompose_preserving (show MeasurePreserving q U ν from ⟨hq,rfl⟩) g hg]
    exact hFinite ν hν ⟨Set.range q,Set.finite_range q,hSupp⟩
  have hGM : Measurable (fun p : (Fin (M+1) → Z) × Fin (M+1) => g (p.1 p.2)) :=
    measurable_from_prod_countable_left (fun i => hg.comp (measurable_pi_apply i))
  have hGI := integrable_bounded_unit (P.prod U)
    (fun p : (Fin (M+1) → Z) × Fin (M+1) => g (p.1 p.2)) hGM (fun p => hgb (p.1 p.2))
  have h := integral_mono hInt.integral_prod_left
    (hGI.integral_prod_left.add (integrable_const C)) hG
  refine h.trans_eq ?_
  exact (integral_add hGI.integral_prod_left (integrable_const C)).trans (by
    rw [empirical_integral_factor μ M g hg hgb,integral_const,probReal_univ,one_smul])

end LeanPapers.DirectSums.Risk
