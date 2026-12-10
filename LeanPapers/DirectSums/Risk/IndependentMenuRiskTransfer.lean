import LeanPapers.DirectSums.Risk.MeasuredMenuRiskTransfer

/-! Expected omission and inverse-weight penalties over independent menu setup. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {R X Y A : Type*} [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] [Fintype A]

/-- Averaging the comparator transfer over independent measurable menu
setup consumes joint omission and inverse-weight moments. The inverse
weight need only be integrable under the joint setup-and-test law. -/
theorem measured_forward_error_of_independent_menu_add {n : ℕ} (ν : Measure R)
    [IsProbabilityMeasure ν] (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (f : X → Y) (hf : Measurable f)
    (labels : R → X → A → Y) (menu : R → X → Law A)
    (hl : ∀ a, Measurable (fun q : R × X => labels q.1 q.2 a))
    (hp : ∀ a, Measurable (fun q : R × X => (menu q.1 q.2).mass a))
    (hInj : ∀ r x, Set.InjOn (labels r x) {a | 0 < (menu r x).mass a})
    (score : R → LabeledSample X Y (n+1) → ℝ)
    (hs : Measurable (fun q : R × LabeledSample X Y (n+1) => score q.1 q.2))
    (hScore : ∀ r z, 0 ≤ score r z ∧ score r z ≤ (n : ℝ)+1)
    (γ ρ : ℝ)
    (hWeight : Integrable (fun q : R×(X×Y) => slotWeightedHit (labels q.1 q.2.1)
      (menu q.1 q.2.1) (f q.2.1) q.2.2) (ν.prod μ))
    (hRegret : ∀ r z, (∑ i, retainedSlotHit γ (labels r (z i).1) (menu r (z i).1)
      (f (z i).1) (z i).2) - score r z ≤ ρ) :
    1 - (∫ r, ((n : ℝ)+1)⁻¹*(∫ z, score r z ∂Measure.pi (fun _ : Fin (n+1) => μ)) ∂ν) ≤
      (∫ z, error (f z.1) z.2 ∂μ) + ρ/((n : ℝ)+1) +
        (∫ q : R×(X×Y), slotOmittedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2 ∂ν.prod μ) +
          γ*(∫ q : R×(X×Y), slotWeightedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2 ∂ν.prod μ) := by
  let o (q : R×(X×Y)) := slotOmittedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2
  let w (q : R×(X×Y)) := slotWeightedHit (labels q.1 q.2.1) (menu q.1 q.2.1) (f q.2.1) q.2.2
  let σ := Measure.pi (fun _ : Fin (n+1) => μ)
  let m := (n : ℝ)+1
  let c := (∫ z, error (f z.1) z.2 ∂μ) + ρ/m
  have hPair : Measurable (fun q : R×(X×Y) => (q.1,q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hy : Measurable (fun q : R×(X×Y) => q.2.2) := measurable_snd.comp measurable_snd
  have hDec : Measurable (fun q : R×(X×Y) => decodedMenuMass (labels q.1 q.2.1) (menu q.1 q.2.1) q.2.2) := by
    unfold decodedMenuMass
    exact Finset.measurable_sum Finset.univ (fun a _ => Measurable.ite
      (measurableSet_eq_fun ((hl a).comp hPair) hy) ((hp a).comp hPair) measurable_const)
  have hoM : Measurable o := Measurable.ite
    ((measurableSet_eq_fun (hf.comp (measurable_fst.comp measurable_snd)) hy).inter
      (measurableSet_eq_fun hDec measurable_const)) measurable_const measurable_const
  have ho : Integrable o (ν.prod μ) := (integrable_const (1 : ℝ)).mono' hoM.aestronglyMeasurable
    (ae_of_all _ (fun q => by unfold o slotOmittedHit; split <;> norm_num))
  have hS : Integrable (fun q : R × LabeledSample X Y (n+1) => score q.1 q.2) (ν.prod σ) :=
    (integrable_const m).mono' hs.aestronglyMeasurable (ae_of_all _ (fun q => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hScore q.1 q.2).1] using (hScore q.1 q.2).2))
  have hLeft : Integrable (fun r => m⁻¹*(∫ z, score r z ∂σ)) ν := hS.integral_prod_left.const_mul _
  have hO : Integrable (fun r => ∫ z, o (r,z) ∂μ) ν := ho.integral_prod_left
  have hW : Integrable (fun r => ∫ z, w (r,z) ∂μ) ν := hWeight.integral_prod_left
  have hPoint : ∀ᵐ r ∂ν, 1-m⁻¹*(∫ z, score r z ∂σ) ≤ c +
      (∫ z, o (r,z) ∂μ) + γ*(∫ z, w (r,z) ∂μ) := by
    filter_upwards [hWeight.prod_right_ae] with r hr
    exact measured_forward_error_le_comparator_add μ f hf (labels r) (menu r)
      (fun a => (hl a).comp (measurable_const.prodMk measurable_id))
      (fun a => (hp a).comp (measurable_const.prodMk measurable_id)) (hInj r) (score r)
      (hs.comp (measurable_const.prodMk measurable_id)) (hScore r) γ ρ hr (hRegret r)
  have hIntegral := integral_mono_ae ((integrable_const (1:ℝ)).sub hLeft)
    (((integrable_const c).add hO).add (hW.const_mul γ)) hPoint
  have h1 : (∫ r, 1-m⁻¹*(∫ z, score r z ∂σ) ∂ν) =
      1 - ∫ r, m⁻¹*(∫ z, score r z ∂σ) ∂ν := by
    rw [integral_sub (integrable_const _) hLeft,integral_const,probReal_univ,one_smul]
  have h2 : (∫ r, c + (∫ z, o (r,z) ∂μ) + γ*(∫ z, w (r,z) ∂μ) ∂ν) =
      (∫ r, c + (∫ z, o (r,z) ∂μ) ∂ν) + ∫ r, γ*(∫ z, w (r,z) ∂μ) ∂ν :=
    integral_add ((integrable_const c).add hO) (hW.const_mul γ)
  have h3 : (∫ r, c + (∫ z, o (r,z) ∂μ) ∂ν) = (∫ _ : R, c ∂ν) +
      ∫ r, ∫ z, o (r,z) ∂μ ∂ν := integral_add (integrable_const c) hO
  have h4 : (∫ r, γ*(∫ z, w (r,z) ∂μ) ∂ν) = γ*(∫ r, ∫ z, w (r,z) ∂μ ∂ν) :=
    integral_const_mul γ _
  change (∫ r, 1-m⁻¹*(∫ z, score r z ∂σ) ∂ν) ≤
    ∫ r, c + (∫ z, o (r,z) ∂μ) + γ*(∫ z, w (r,z) ∂μ) ∂ν at hIntegral
  rw [h1,h2,h3,integral_const,probReal_univ,one_smul,h4,
    ← integral_prod o ho,← integral_prod w hWeight] at hIntegral
  exact hIntegral

end LeanPapers.DirectSums.Risk
