import LeanPapers.DirectSums.Risk.DominatedMeasureCompactness
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The Radon–Nikodym step for the compact family of abstract success scores. -/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {I X : Type*} [MeasurableSpace X]

theorem exists_consistentSuccessDensities {μ : Measure X} [IsFiniteMeasure μ]
    {agree : I → I → MeasurableEvent X} {separate : Finset I → MeasurableEvent X}
    {ν : I → Measure X} (h : ConsistentSuccessMeasures μ agree separate ν) :
    ∃ w : I → X → ℝ≥0∞,
      (∀ i, Measurable (w i)) ∧ (∀ i, w i ≤ᵐ[μ] 1) ∧
      (∀ i j, w i =ᵐ[μ.restrict (agree i j).val] w j) ∧
      (∀ F : Finset I, (fun x => ∑ i ∈ F, w i x) ≤ᵐ[μ.restrict (separate F).val] 1) ∧
      ∀ i, (∫⁻ x, w i x ∂μ) = ν i Set.univ := by
  classical
  obtain ⟨hd,ha,hb⟩ := h
  letI (i : I) : IsFiniteMeasure (ν i) := ⟨(hd i Set.univ).trans_lt (measure_lt_top μ _)⟩
  let w (i : I) := (ν i).rnDeriv μ
  have hM (i : I) : Measurable (w i) := Measure.measurable_rnDeriv _ _
  have hInt (i : I) (s : MeasurableEvent X) : ∫⁻ x in s.val, w i x ∂μ = ν i s.val :=
    Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (hd i)) s.property
  refine ⟨w,hM,fun i => Measure.rnDeriv_le_one_of_le (hd i),?_,?_,fun i => ?_⟩
  · intro i j
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (hM i).aemeasurable (hM j).aemeasurable
    intro s hs _
    rw [Measure.restrict_restrict hs,hInt i ⟨s ∩ (agree i j).val,hs.inter (agree i j).property⟩,
      hInt j ⟨s ∩ (agree i j).val,hs.inter (agree i j).property⟩]
    exact ha i j ⟨s,hs⟩
  · intro F
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Finset.measurable_sum F (fun i _ => hM i))
    intro s hs _
    rw [Measure.restrict_restrict hs,lintegral_finset_sum F (fun i _ => hM i)]
    have he (i : I) := hInt i ⟨s ∩ (separate F).val,hs.inter (separate F).property⟩
    simp only [he,Pi.one_apply,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact hb F ⟨s,hs⟩
  · simpa only [Measure.restrict_univ] using hInt i ⟨Set.univ,MeasurableSet.univ⟩

/-- Finite feasibility yields globally compatible measurable normalized success weights. -/
theorem exists_consistentSuccessDensities_of_finite (μ : Measure X) [IsFiniteMeasure μ]
    (agree : I → I → MeasurableEvent X) (separate : Finset I → MeasurableEvent X) (level : I → ℝ≥0∞)
    (hf : ∀ F : Finset I, ∃ ν : I → Measure X, ConsistentSuccessMeasures μ agree separate ν ∧
      ∀ i ∈ F, level i ≤ ν i Set.univ) :
    ∃ w : I → X → ℝ≥0∞,
      (∀ i, Measurable (w i)) ∧ (∀ i, w i ≤ᵐ[μ] 1) ∧
      (∀ i j, w i =ᵐ[μ.restrict (agree i j).val] w j) ∧
      (∀ F : Finset I, (fun x => ∑ i ∈ F, w i x) ≤ᵐ[μ.restrict (separate F).val] 1) ∧
      ∀ i, level i ≤ ∫⁻ x, w i x ∂μ := by
  obtain ⟨ν,hν,hLevel⟩ := exists_consistentSuccessMeasures_of_finite μ agree separate level hf
  obtain ⟨w,hM,hUnit,hAgree,hSeparate,hInt⟩ := exists_consistentSuccessDensities hν
  exact ⟨w,hM,hUnit,hAgree,hSeparate,fun i => (hInt i).symm ▸ hLevel i⟩

end LeanPapers.DirectSums.Risk
