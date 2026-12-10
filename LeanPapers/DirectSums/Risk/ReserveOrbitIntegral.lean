import LeanPapers.DirectSums.Risk.MeasurableReserveOrbit
import LeanPapers.DirectSums.Risk.EmpiricalLawExtension

/-! Finite orbit comparisons transfer to arbitrary iid reserve laws. -/

open MeasureTheory Set
open scoped Classical BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Z : Type*} {k : ℕ}

private theorem orbit_fiber_card {s t : Fin k → Z} (ht : t ∈ sampleOrbit s) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin k) => s ∘ (⇑p) = t)).card =
    (Finset.univ.filter (fun p : Equiv.Perm (Fin k) => s ∘ (⇑p) = s)).card := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ht
  let translation : {p : Equiv.Perm (Fin k) // s ∘ p = s} ≃ {p : Equiv.Perm (Fin k) // s ∘ p = s ∘ e} :=
    { toFun := fun p => ⟨e.trans p.val,congrArg (fun r : Fin k → Z => r ∘ e) p.property⟩
      invFun := fun p => ⟨e.symm.trans p.val,by
        funext i
        simpa only [Function.comp_apply,Equiv.trans_apply,e.apply_symm_apply] using
          congrFun p.property (e.symm i)⟩
      left_inv := fun p => Subtype.ext (Equiv.ext (fun i => by simp))
      right_inv := fun p => Subtype.ext (Equiv.ext (fun i => by simp)) }
  simpa only [Fintype.card_subtype] using (Fintype.card_congr translation).symm

private theorem perm_sum_eq_stabilizer_mul (s : Fin k → Z) (f : (Fin k → Z) → ℝ) :
    (∑ p : Equiv.Perm (Fin k), f (s ∘ p)) =
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin k) => s ∘ (⇑p) = s)).card:ℝ) *
        (∑ t ∈ sampleOrbit s, f t) := by
  have hMaps (e : Equiv.Perm (Fin k)) (_ : e ∈ Finset.univ) : s ∘ e ∈ sampleOrbit s :=
    Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps (fun p => f (s ∘ p)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hEq : (∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin k) => s ∘ (⇑p) = t), f (s ∘ p)) =
      ∑ _p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin k) => s ∘ (⇑p) = t), f t := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [hEq,Finset.sum_const,nsmul_eq_mul,orbit_fiber_card ht]

/-- The law of an iid reserve sample is invariant under each permutation.
Equal fiber cardinalities then let a bound averaged over distinct orderings
pass directly to the actual iid distribution, even for non-atomic laws. -/
theorem integral_iid_le_of_orbit_sums {Z : Type*} [MeasurableSpace Z] {k : ℕ}
    (D : Measure Z) [IsProbabilityMeasure D] (f g : (Fin k → Z) → ℝ)
    (hf : Integrable f (Measure.pi (fun _ : Fin k => D)))
    (hg : Integrable g (Measure.pi (fun _ : Fin k => D)))
    (h : ∀ s, (∑ t ∈ sampleOrbit s, f t) ≤ ∑ t ∈ sampleOrbit s, g t) :
    (∫ s, f s ∂Measure.pi (fun _ : Fin k => D)) ≤ ∫ s, g s ∂Measure.pi (fun _ : Fin k => D) := by
  let μ := Measure.pi (fun _ : Fin k => D)
  have hPres (e : Equiv.Perm (Fin k)) : MeasurePreserving (fun s : Fin k → Z => s ∘ e) μ μ :=
    iid_measurePreserving_precompose_of_injective D e.injective
  have hPoint (s : Fin k → Z) : (∑ p : Equiv.Perm (Fin k), f (s ∘ p)) ≤
      ∑ p : Equiv.Perm (Fin k), g (s ∘ p) := by
    rw [perm_sum_eq_stabilizer_mul,perm_sum_eq_stabilizer_mul]
    exact mul_le_mul_of_nonneg_left (h s) (by positivity)
  have hIf (e : Equiv.Perm (Fin k)) : Integrable (fun s : Fin k → Z => f (s ∘ e)) μ :=
    (hPres e).integrable_comp_of_integrable hf
  have hIg (e : Equiv.Perm (Fin k)) : Integrable (fun s : Fin k → Z => g (s ∘ e)) μ :=
    (hPres e).integrable_comp_of_integrable hg
  have hInt := integral_mono (integrable_finset_sum Finset.univ (fun e _ => hIf e))
    (integrable_finset_sum Finset.univ (fun e _ => hIg e)) hPoint
  rw [integral_finset_sum Finset.univ (fun e _ => hIf e),
    integral_finset_sum Finset.univ (fun e _ => hIg e)] at hInt
  have he (a : (Fin k → Z) → ℝ) (ha : Integrable a μ) (e : Equiv.Perm (Fin k)) :
      (∫ s : Fin k → Z, a (s ∘ e) ∂μ) = ∫ s, a s ∂μ := by
    have hm : AEStronglyMeasurable a (μ.map (fun s : Fin k → Z => s ∘ e)) :=
      (hPres e).map_eq.symm ▸ ha.aestronglyMeasurable
    rw [← integral_map (hPres e).measurable.aemeasurable hm,(hPres e).map_eq]
  simp only [he f hf,he g hg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hInt
  exact le_of_mul_le_mul_left hInt (by exact_mod_cast Fintype.card_pos)

end LeanPapers.DirectSums.Risk
