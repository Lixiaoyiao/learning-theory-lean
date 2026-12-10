import LeanPapers.DirectSums.Risk.DeterministicMeasuredForward

/-! Independent setup data and finite setup randomness in the actual iid learner. -/

open MeasureTheory
open scoped Classical BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def setupMix {Q E U : Type*} [Fintype E] [Fintype U]
    (seed : Law E) (p : Q → E → Law U) (q : Q) : Law (E × U) where
  mass a := seed.mass a.1 * (p q a.1).mass a.2
  mass_nonneg a := mul_nonneg (seed.mass_nonneg _) ((p q _).mass_nonneg _)
  sum_mass := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,Law.sum_mass,mul_one]
    exact seed.sum_mass

private theorem labelMass_setupMix {Q E U Y : Type*} [Fintype E] [Fintype U]
    (seed : Law E) (p : Q → E → Law U) (labels : Q → E → U → Y) (q : Q) (y : Y) :
    menuLabelMass (fun a => labels q a.1 a.2) (setupMix seed p q) y =
      seed.expect (fun e => menuLabelMass (labels q e) (p q e) y) := by
  unfold menuLabelMass Law.expect setupMix
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by split <;> simp_all)

variable {X Y E W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
  [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableEq Y] [Fintype E] [Nonempty E]
  [Fintype W] [Nonempty W]

/-- Independent setup samples, arbitrary finite setup randomness and uniform
test insertion can all be used by the same deterministic measurable learner.
The right side is the original ordered-pool score averaged over setup. -/
theorem exists_measurable_deterministic_forward_of_independent_setup {t n : ℕ} (k : ℕ)
    (seed : Law E) (default : Y)
    (P : (LabeledSample X Y t × E) → (Fin (n+1) → X) → (Fin (n+1) → Y) → Fin (n+1) → Law W)
    (labels : (LabeledSample X Y t × E) → (Fin (n+1) → X) → Fin (n+1) → W → Y)
    (hP : ∀ i a, Measurable (fun q : (LabeledSample X Y t × E) × ((Fin (n+1) → X) × (Fin (n+1) → Y)) =>
      (P q.1 q.2.1 q.2.2 i).mass a))
    (hL : ∀ i a, Measurable (fun q : (LabeledSample X Y t × E) × (Fin (n+1) → X) => labels q.1 q.2 i a))
    (hC : ∀ r x y y' i, (∀ j < i, y j = y' j) → P r x y i = P r x y' i) :
    ∃ A : Learner X Y ((k+1)+(t+n)),
      Measurable (fun sx : LabeledSample X Y ((k+1)+(t+n)) × X => A sx.1 sx.2) ∧
      ∀ (D : Measure (X×Y)), IsProbabilityMeasure D → ∀ H : Set (X→Y),
        measuredAgnosticExcess H D A ≤
          1 - (∫ s : LabeledSample X Y t,
            seed.expect (fun e => ((n : ℝ)+1)⁻¹ * (∫ z : Fin (n+1) → X×Y,
              ∑ i, decodedMenuMass (labels (s,e) (Prod.fst ∘ z) i)
                (P (s,e) (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2 ∂Measure.pi (fun _ => D)))
              ∂Measure.pi (fun _ => D)) -
          sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂D) '' H) + 2/((k:ℝ)+1) := by
  let Q := LabeledSample X Y (t+n) × X
  let U := Fin (n+1) × W
  let toQ (q : Q) (e : E) : (LabeledSample X Y t × E) × (LabeledSample X Y n × X) :=
    ((q.1 ∘ Fin.castAdd n,e),(q.1 ∘ Fin.natAdd t,q.2))
  have hTo (e : E) : Measurable (fun q => toQ q e) := by
    have hs : Measurable (fun q : Q => q.1 ∘ Fin.castAdd n) := measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (Fin.castAdd n i)).comp measurable_fst
    have hc : Measurable (fun q : Q => q.1 ∘ Fin.natAdd t) := measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (Fin.natAdd t i)).comp measurable_fst
    exact (hs.prodMk measurable_const).prodMk (hc.prodMk measurable_snd)
  let l (q : Q) (e : E) (a : U) := forwardInsertionLabels labels (toQ q e) a
  let p (q : Q) (e : E) : Law U := forwardInsertionLaw default P (toQ q e)
  let labs (q : Q) (a : E×U) := l q a.1 a.2
  let mass (q : Q) := setupMix seed p q
  have hl (a : E×U) : Measurable (fun q => labs q a) :=
    (measurable_forwardInsertionLabels labels hL a.2).comp (hTo a.1)
  have hp (a : E×U) : Measurable (fun q => (mass q).mass a) := measurable_const.mul
    ((measurable_forwardInsertionLaw_mass default P hP a.2).comp (hTo a.1))
  obtain ⟨A,hA,hBound⟩ := exists_measurable_reserve_agnosticLearner k labs mass hl hp
  refine ⟨A,hA,fun D hD H => ?_⟩
  letI := hD
  let S := Measure.pi (fun _ : Fin t => D)
  let V := Measure.pi (fun _ : Fin (n+1) => D)
  let hit (s : LabeledSample X Y t) (e : E) (z : Fin (n+1) → X×Y) :=
    decodedMenuMass (forwardInsertionLabels labels ((s,e),Fin.tail z,(z 0).1))
      (forwardInsertionLaw default P ((s,e),Fin.tail z,(z 0).1)) (z 0).2
  let F (w : LabeledSample X Y t × (Fin (n+1) → X×Y)) := 1 - seed.expect (fun e => hit w.1 e w.2)
  have hArg (e : E) : Measurable (fun w : LabeledSample X Y t × (Fin (n+1) → X×Y) =>
      ((w.1,e),Fin.tail w.2,(w.2 0).1)) :=
    (measurable_fst.prodMk measurable_const).prodMk
      ((measurable_pi_iff.mpr (fun j => (measurable_pi_apply j.succ).comp measurable_snd)).prodMk
        (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)))
  have hHit (e : E) : Measurable (fun w : LabeledSample X Y t × (Fin (n+1) → X×Y) => hit w.1 e w.2) := by
    unfold hit decodedMenuMass
    exact Finset.measurable_sum _ (fun a _ => Measurable.ite
      (measurableSet_eq_fun ((measurable_forwardInsertionLabels labels hL a).comp (hArg e))
        (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd)))
      ((measurable_forwardInsertionLaw_mass default P hP a).comp (hArg e)) measurable_const)
  have hb (s : LabeledSample X Y t) (e : E) (z : Fin (n+1) → X×Y) : 0 ≤ hit s e z ∧ hit s e z ≤ 1 :=
    ⟨menuLabelMass_nonneg _ _ _,menuLabelMass_le_one _ _ _⟩
  have hM : Measurable F := Measurable.const_sub (Finset.measurable_sum _ (fun e _ =>
    measurable_const.mul (hHit e))) _
  have hI : Integrable F (S.prod V) := (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable
    (ae_of_all _ (fun w => by
      have h0 := seed.expect_nonneg (fun e => hit w.1 e w.2) (fun e => (hb w.1 e w.2).1)
      have h1 := seed.expect_le_one (fun e => hit w.1 e w.2) (fun e => (hb w.1 e w.2).2)
      change ‖1 - seed.expect (fun e => hit w.1 e w.2)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
      exact sub_le_self _ h0))
  have hMove : MeasurePreserving (fun z : Fin (t+n+1) → X×Y =>
      (Fin.tail z ∘ Fin.castAdd n, Fin.cons (z 0) (Fin.tail z ∘ Fin.natAdd t)))
      (Measure.pi (fun _ => D)) (S.prod V) := by
    let C := Measure.pi (fun _ : Fin n => D)
    let R := Measure.pi (fun _ : Fin t => D)
    have hSplit := iid_split_reserve_test D t n
    have hCR : MeasurePreserving Prod.swap (C.prod R) (R.prod C) := Measure.measurePreserving_swap
    have hCD : MeasurePreserving Prod.swap (C.prod D) (D.prod C) := Measure.measurePreserving_swap
    have hAt := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => D) 0
    have hTogether := ((MeasurePreserving.id R).prod hAt.symm).comp
      (((MeasurePreserving.id R).prod hCD).comp ((measurePreserving_prodAssoc R C D).comp
        ((hCR.prod (MeasurePreserving.id D)).comp ((measurePreserving_prodAssoc C R D).symm.comp hSplit))))
    convert hTogether using 1
    funext z
    apply Prod.ext
    · rfl
    · change Fin.cons (z 0) (Fin.tail z ∘ Fin.natAdd t) =
        Fin.insertNth (α := fun _ : Fin (n+1) => X×Y) 0 (z 0) (Fin.tail z ∘ Fin.natAdd t)
      exact (Fin.insertNth_zero' _ _).symm
  have hAvg (s : LabeledSample X Y t) :
      (∫ z, F (s,z) ∂V) = 1 - seed.expect (fun e => ((n : ℝ)+1)⁻¹ *
        (∫ z : Fin (n+1) → X×Y, ∑ i, decodedMenuMass (labels (s,e) (Prod.fst ∘ z) i)
           (P (s,e) (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2 ∂V)) := by
    have hInt (e : E) : Integrable (hit s e) V := (integrable_const (1:ℝ)).mono'
      ((hHit e).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb s e z).1] using (hb s e z).2))
    change (∫ z, 1 - (∑ e, seed.mass e * hit s e z) ∂V) = _
    rw [integral_sub (integrable_const _) (integrable_finset_sum _ (fun e _ => (hInt e).const_mul _)),
      integral_const,probReal_univ,one_smul,integral_finset_sum _ (fun e _ => (hInt e).const_mul _)]
    simp_rw [integral_const_mul]
    congr 1
    exact Finset.sum_congr rfl (fun e _ => congrArg (seed.mass e * ·)
      (iid_integral_forwardInsertion_accuracy default P labels hP hL hC (s,e) D))
  have h := hBound D hD H
  let loss (q : (X×Y) × LabeledSample X Y (t+n)) :=
    1 - menuLabelMass (labs (q.2,q.1.1)) (mass (q.2,q.1.1)) q.1.2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t+n+1) => X×Y) 0
  let C := Measure.pi (fun _ : Fin (t+n) => D)
  have hE := measurePreserving_piFinSuccAbove (fun _ : Fin (t+n+1) => D) 0
  have hLossM : Measurable loss := by
    have hm : Measurable (fun q : (X×Y) × LabeledSample X Y (t+n) => (q.2,q.1.1)) :=
      measurable_snd.prodMk (measurable_fst.comp measurable_fst)
    unfold loss menuLabelMass
    apply Measurable.const_sub
    exact Finset.measurable_sum _ (fun a _ => Measurable.ite
      (measurableSet_eq_fun ((hl a).comp hm) (measurable_snd.comp measurable_fst))
      ((hp a).comp hm) measurable_const)
  have hLossI : Integrable loss (D.prod C) := (integrable_const (1:ℝ)).mono' hLossM.aestronglyMeasurable
    (ae_of_all _ (fun q => by
      change ‖1 - menuLabelMass (labs (q.2,q.1.1)) (mass (q.2,q.1.1)) q.1.2‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (menuLabelMass_le_one _ _ _))]
      exact sub_le_self _ (menuLabelMass_nonneg _ _ _)))
  have hPoint (z : Fin (t+n+1) → X×Y) : loss (e z) =
      F (Fin.tail z ∘ Fin.castAdd n, Fin.cons (z 0) (Fin.tail z ∘ Fin.natAdd t)) := by
    unfold loss F labs mass
    rw [labelMass_setupMix]
    simp only [hit,l,p,toQ]
    rfl
  let avg (s : LabeledSample X Y t) := seed.expect (fun e => ((n : ℝ)+1)⁻¹ *
    (∫ z : Fin (n+1) → X×Y, ∑ i, decodedMenuMass (labels (s,e) (Prod.fst ∘ z) i)
      (P (s,e) (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2 ∂V))
  have hFinal : (∫ u : LabeledSample X Y (t+n), ∫ z, loss (z,u) ∂D ∂C) = 1 - ∫ s, avg s ∂S := by
    rw [← integral_prod_symm _ hLossI,← hE.integral_comp' loss]
    change (∫ z : Fin (t+n+1) → X×Y, loss (e z) ∂Measure.pi (fun _ => D)) = _
    simp_rw [hPoint]
    rw [← integral_map hMove.measurable.aemeasurable hM.aestronglyMeasurable,hMove.map_eq,integral_prod _ hI]
    change (∫ s, ∫ z, F (s,z) ∂V ∂S) = _
    simp_rw [hAvg]
    have hIA : Integrable avg S := by
      have h : Integrable (fun s => ∫ z, F (s,z) ∂V) S := hI.integral_prod_left
      apply ((integrable_const (μ := S) (1:ℝ)).sub h).congr
      exact ae_of_all _ fun s => by
        change 1 - (∫ z, F (s,z) ∂V) = avg s
        rw [hAvg]
        change 1 - (1 - avg s) = avg s
        ring
    change (∫ s, (1:ℝ) - avg s ∂S) = 1 - ∫ s, avg s ∂S
    rw [integral_sub (integrable_const _) hIA,integral_const,probReal_univ,one_smul]
  change _ ≤ (∫ u : LabeledSample X Y (t+n), ∫ z, loss (z,u) ∂D ∂C) - _ + _ at h
  rw [hFinal] at h
  exact h

end LeanPapers.DirectSums.Risk
