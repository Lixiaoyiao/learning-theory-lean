import LeanPapers.DirectSums.Risk.IIDMeasuredReserveRounding
import LeanPapers.DirectSums.Risk.MeasuredForwardAccuracy

/-! Uniform insertion and reserve rounding for measurable causal forward rules. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {R X Y W : Type*} [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableEq Y] [Fintype W] [Nonempty W]

/-- A causal measurable forward rule yields a deterministic jointly measurable
learner. Its population excess is bounded by the average ordered-pool regret
plus the independent reserve error. -/
theorem exists_measurable_deterministic_forward_learner {n : ℕ} (k : ℕ) (r : R) (default : Y)
    (P : R → (Fin (n+1) → X) → (Fin (n+1) → Y) → Fin (n+1) → Law W)
    (labels : R → (Fin (n+1) → X) → Fin (n+1) → W → Y)
    (hP : ∀ i a, Measurable (fun q : R × ((Fin (n+1) → X) × (Fin (n+1) → Y)) =>
      (P q.1 q.2.1 q.2.2 i).mass a))
    (hL : ∀ i a, Measurable (fun q : R × (Fin (n+1) → X) => labels q.1 q.2 i a))
    (hC : ∀ r x y y' i, (∀ j < i, y j = y' j) → P r x y i = P r x y' i) :
    ∃ A : Learner X Y ((k+1)+n),
      Measurable (fun sx : LabeledSample X Y ((k+1)+n) × X => A sx.1 sx.2) ∧
      ∀ (D : Measure (X×Y)), IsProbabilityMeasure D → ∀ H : Set (X→Y),
        measuredAgnosticExcess H D A ≤
          1 - ((n : ℝ)+1)⁻¹ * (∫ z : Fin (n+1) → X×Y,
            ∑ i, decodedMenuMass (labels r (Prod.fst ∘ z) i)
              (P r (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2 ∂Measure.pi (fun _ => D)) -
          sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂D) '' H) + 2/((k:ℝ)+1) := by
  let l (q : LabeledSample X Y n × X) := forwardInsertionLabels labels (r,q)
  let p (q : LabeledSample X Y n × X) := forwardInsertionLaw default P (r,q)
  have hl (a : Fin (n+1) × W) : Measurable (fun q => l q a) :=
    (measurable_forwardInsertionLabels labels hL a).comp (measurable_const.prodMk measurable_id)
  have hp (a : Fin (n+1) × W) : Measurable (fun q => (p q).mass a) :=
    (measurable_forwardInsertionLaw_mass default P hP a).comp (measurable_const.prodMk measurable_id)
  obtain ⟨A,hA,hB⟩ := exists_measurable_reserve_agnosticLearner k l p hl hp
  refine ⟨A,hA,fun D hD H => ?_⟩
  letI := hD
  let C := Measure.pi (fun _ : Fin n => D)
  let hit (t : (X×Y) × LabeledSample X Y n) := menuLabelMass (l (t.2,t.1.1)) (p (t.2,t.1.1)) t.1.2
  have hArg : Measurable (fun t : (X×Y) × LabeledSample X Y n => (t.2,t.1.1)) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hHit : Measurable hit := by
    unfold hit menuLabelMass
    exact Finset.measurable_sum _ (fun a _ => Measurable.ite
      (measurableSet_eq_fun ((hl a).comp hArg) (measurable_snd.comp measurable_fst))
      ((hp a).comp hArg) measurable_const)
  have hInt : Integrable hit (D.prod C) := (integrable_const (1:ℝ)).mono' hHit.aestronglyMeasurable
    (ae_of_all _ (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (menuLabelMass_nonneg _ _ _)]
      exact menuLabelMass_le_one _ _ _))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X×Y) 0
  have hE := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => D) 0
  have hScore := iid_integral_forwardInsertion_accuracy default P labels hP hL hC r D
  change (∫ z, hit (e z) ∂Measure.pi (fun _ => D)) = _ at hScore
  rw [← integral_map hE.measurable.aemeasurable hHit.aestronglyMeasurable,hE.map_eq,
      integral_prod_symm _ hInt] at hScore
  have hLoss : (∫ s : Fin n → X×Y, ∫ z, 1 - menuLabelMass (l (s,z.1)) (p (s,z.1)) z.2 ∂D ∂C) =
      1 - (∫ s, ∫ z, hit (z,s) ∂D ∂C) := by
    have hh : Integrable (fun t : (LabeledSample X Y n) × (X×Y) => hit t.swap) (C.prod D) := hInt.swap
    have hLeft : Integrable (fun s => ∫ z, hit (z,s) ∂D) C := hh.integral_prod_left
    calc
      _ = ∫ s, 1 - (∫ z, hit (z,s) ∂D) ∂C := by
        apply integral_congr_ae
        filter_upwards [hh.prod_right_ae] with s hs
        have hi : Integrable (fun z => hit (z,s)) D := hs
        change (∫ z, (1:ℝ) - hit (z,s) ∂D) = _
        rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
      _ = _ := by
        rw [integral_sub (integrable_const _) hLeft,integral_const,probReal_univ,one_smul]
  have h := hB D hD H
  change _ ≤ (∫ s : Fin n → X×Y, ∫ z, 1 - menuLabelMass (l (s,z.1)) (p (s,z.1)) z.2 ∂D ∂C) - _ + _ at h
  rw [hLoss,hScore] at h
  exact h

end LeanPapers.DirectSums.Risk
