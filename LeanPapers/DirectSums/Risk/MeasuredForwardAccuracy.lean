import LeanPapers.DirectSums.Risk.MeasurableForwardInsertion

/-! Uniform test insertion has the expected averaged forward score under
an arbitrary iid law on the actual labeled sample space. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def moveTest {Z : Type*} [MeasurableSpace Z] {n : ℕ} (i : Fin (n+1)) :
    (Fin (n+1) → Z) ≃ᵐ (Fin (n+1) → Z) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Z) 0).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Z) i).symm

private theorem moveTest_preserves {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (i : Fin (n+1)) (μ : Measure Z) [IsProbabilityMeasure μ] :
    MeasurePreserving (moveTest i) (Measure.pi (fun _ : Fin (n+1) => μ))
      (Measure.pi (fun _ : Fin (n+1) => μ)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0)

variable {R X Y A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

omit [Nonempty A] in
/-- Causal measurable finite-slot play, composed with the insertion kernel,
has iid test accuracy exactly equal to its average ordered-pool accuracy.
The setup parameter can be fixed before drawing the independent pool. -/
theorem iid_integral_forwardInsertion_accuracy {n : ℕ} (default : Y)
    (P : R → (Fin (n+1) → X) → (Fin (n+1) → Y) → Fin (n+1) → Law A)
    (labels : R → (Fin (n+1) → X) → Fin (n+1) → A → Y)
    (hP : ∀ i a, Measurable (fun q : R × ((Fin (n+1) → X) × (Fin (n+1) → Y)) =>
      (P q.1 q.2.1 q.2.2 i).mass a))
    (hL : ∀ i a, Measurable (fun q : R × (Fin (n+1) → X) => labels q.1 q.2 i a))
    (hC : ∀ r x y y' i, (∀ j < i, y j = y' j) → P r x y i = P r x y' i)
    (r : R) (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    (∫ z : Fin (n+1) → X×Y, decodedMenuMass (forwardInsertionLabels labels (r,Fin.tail z,(z 0).1))
      (forwardInsertionLaw default P (r,Fin.tail z,(z 0).1)) (z 0).2 ∂Measure.pi (fun _ => μ)) =
      ((n : ℝ)+1)⁻¹ * ∫ z : Fin (n+1) → X×Y,
        ∑ i, decodedMenuMass (labels r (Prod.fst ∘ z) i) (P r (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2
        ∂Measure.pi (fun _ => μ) := by
  let σ := Measure.pi (fun _ : Fin (n+1) => μ)
  let g (i : Fin (n+1)) (z : Fin (n+1) → X×Y) :=
    decodedMenuMass (labels r (Prod.fst ∘ z) i) (P r (Prod.fst ∘ z) (Prod.snd ∘ z) i) (z i).2
  have hX : Measurable (fun z : Fin (n+1) → X×Y => Prod.fst ∘ z) :=
    measurable_pi_iff.mpr (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hY : Measurable (fun z : Fin (n+1) → X×Y => Prod.snd ∘ z) :=
    measurable_pi_iff.mpr (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hgM (i : Fin (n+1)) : Measurable (g i) := by
    unfold g decodedMenuMass
    apply Finset.measurable_sum
    intro a _
    exact Measurable.ite
      (measurableSet_eq_fun ((hL i a).comp (measurable_const.prodMk hX))
        (measurable_snd.comp (measurable_pi_apply i)))
      ((hP i a).comp (measurable_const.prodMk (hX.prodMk hY))) measurable_const
  have hgB (i : Fin (n+1)) (z : Fin (n+1) → X×Y) : 0 ≤ g i z ∧ g i z ≤ 1 := by
    let p := P r (Prod.fst ∘ z) (Prod.snd ∘ z) i
    change 0 ≤ ∑ a, (if labels r (Prod.fst ∘ z) i a = (z i).2 then p.mass a else 0) ∧
      (∑ a, if labels r (Prod.fst ∘ z) i a = (z i).2 then p.mass a else 0) ≤ 1
    refine ⟨Finset.sum_nonneg (fun a _ => by split <;> simp [p.mass_nonneg]),?_⟩
    rw [← p.sum_mass]
    exact Finset.sum_le_sum (fun a _ => by split <;> simp [p.mass_nonneg])
  have hInt (i : Fin (n+1)) (e : (Fin (n+1) → X×Y) → (Fin (n+1) → X×Y)) (he : Measurable e) :
      Integrable (fun z => g i (e z)) σ :=
    (integrable_const (1 : ℝ)).mono' ((hgM i).comp he).aestronglyMeasurable (ae_of_all _ (fun z => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hgB i (e z)).1] using (hgB i (e z)).2))
  have hPoint (z : Fin (n+1) → X×Y) :
      decodedMenuMass (forwardInsertionLabels labels (r,Fin.tail z,(z 0).1))
        (forwardInsertionLaw default P (r,Fin.tail z,(z 0).1)) (z 0).2 =
        ((n : ℝ)+1)⁻¹ * ∑ i, g i (moveTest i z) := by
    rw [decodedMenuMass_forwardInsertion]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    let e := moveTest (Z := X×Y) i
    have hE : e z = Fin.insertNth (α := fun _ : Fin (n+1) => X×Y) i (z 0) (Fin.tail z) := rfl
    let x := Fin.insertNth (α := fun _ : Fin (n+1) => X) i (z 0).1 (fun j => (z j.succ).1)
    let y := Fin.insertNth (α := fun _ : Fin (n+1) => Y) i default (fun j => (z j.succ).2)
    have hx : x = Prod.fst ∘ e z := by
      funext j
      have hh : ∀ j, x j = (Prod.fst ∘ e z) j := i.forall_iff_succAbove.mpr ⟨by
        simp [x,hE],fun k => by simp [x,hE,Fin.tail_def]⟩
      exact hh j
    have hy (j : Fin (n+1)) (hj : j < i) : y j = (Prod.snd ∘ e z) j := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) (ne_of_lt hj)
      simp [y,hE,Fin.tail_def]
    have hp := hC r x y (Prod.snd ∘ e z) i hy
    have hAt : (e z i).2 = (z 0).2 := by rw [hE,Fin.insertNth_apply_same]
    change decodedMenuMass (labels r x i) (P r x y i) (z 0).2 =
      decodedMenuMass (labels r (Prod.fst ∘ e z) i) (P r (Prod.fst ∘ e z) (Prod.snd ∘ e z) i) (e z i).2
    rw [hp,hx,hAt]
  simp_rw [hPoint]
  change (∫ z, ((n : ℝ)+1)⁻¹ * ∑ i, g i (moveTest i z) ∂σ) =
    ((n : ℝ)+1)⁻¹ * ∫ z, ∑ i, g i (id z) ∂σ
  rw [integral_const_mul,integral_finset_sum Finset.univ (fun i _ => hInt i (moveTest i) (moveTest i).measurable),
      integral_finset_sum Finset.univ (fun i _ => hInt i id measurable_id)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (moveTest_preserves i μ).integral_comp' (g i)

end LeanPapers.DirectSums.Risk
