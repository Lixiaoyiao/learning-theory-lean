import LeanPapers.DirectSums.Risk.MeasureBooleanAlgebra
import LeanPapers.DirectSums.Risk.FreshCoordinateNullAvoidance
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.SpecificLimits.Basic

/-! The complete probability algebra of an arbitrary family of random binary reals. -/

namespace LeanPapers.DirectSums.Risk

open Set Filter MeasureTheory
open scoped Classical ENNReal
open scoped Topology
noncomputable section

private abbrev fairBitMeasure : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private theorem fairBit_singleton (b : Bool) : fairBitMeasure {b} = (1/2:ℝ≥0∞) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
  norm_num

/-- The fair product probability measure on binary sequences. -/
abbrev fairBinaryRealMeasure : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fairBitMeasure)

instance : NoAtoms fairBinaryRealMeasure where
  measure_singleton x := by
    have hBound (n : ℕ) : fairBinaryRealMeasure {x} ≤ (1/2:ℝ≥0∞)^n := calc
      _ ≤ fairBinaryRealMeasure ((Finset.range n : Set ℕ).pi (fun i => ({x i} : Set Bool))) :=
        measure_mono (by intro y hy; subst y; exact fun i _ => mem_singleton _)
      _ = _ := by
        rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
        simp only [fairBit_singleton,Finset.prod_const,Finset.card_range]
    exact le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2:ℝ≥0∞) < 1))
        (Eventually.of_forall hBound)) (zero_le _)

/-- Independent fair binary reals indexed by I. -/
abbrev randomRealProductMeasure (I : Type*) : Measure (I → (ℕ → Bool)) :=
  Measure.infinitePi (fun _ : I => fairBinaryRealMeasure)

/-- The complete Boolean probability algebra on I many binary real coordinates. -/
abbrev RandomRealProbabilityAlgebra (I : Type*) :=
  MeasurableEventGerm (randomRealProductMeasure I)

/-- In the random-real probability algebra, evaluation in an almost-everywhere
null family has Boolean value bottom at every fresh coordinate. -/
theorem randomRealFresh_null_event_eq_bot {I : Type*} (S : Set I) (j : I) (hj : j ∉ S)
    {A : Set ((S → (ℕ → Bool)) × (ℕ → Bool))} (hA : MeasurableSet A)
    (hNull : ∀ᵐ v ∂randomRealProductMeasure S, fairBinaryRealMeasure (Prod.mk v ⁻¹' A) = 0) :
    (MeasurableEventGerm.ofSet
      ((fun ω : I → (ℕ → Bool) => (S.restrict ω,ω j)) ⁻¹' A)
      (hA.preimage (measurePreserving_restrict_with_fresh_coordinate
        (fun _ : I => fairBinaryRealMeasure) S j hj).measurable) : RandomRealProbabilityAlgebra I) = ⊥ :=
  (MeasurableEventGerm.ofSet_eq_bot_iff _).mpr
    (infinitePi_fresh_coordinate_avoids_null_sections (fun _ : I => fairBinaryRealMeasure) S j hj hA hNull)

/-- Distinct coordinates give distinct reals with probability one. -/
theorem randomRealCoordinates_ae_distinct {I : Type*} {i j : I} (hij : i ≠ j) :
    ∀ᵐ x ∂randomRealProductMeasure I, x i ≠ x j := by
  let S : Set I := {i}
  let k : S := ⟨i,mem_singleton i⟩
  let A : Set ((S → (ℕ → Bool)) × (ℕ → Bool)) := {p | p.1 k = p.2}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst) measurable_snd
  have hNull : ∀ᵐ v ∂Measure.infinitePi (fun _ : S => fairBinaryRealMeasure),
      fairBinaryRealMeasure (Prod.mk v ⁻¹' A) = 0 := Eventually.of_forall (fun v => by
        have hEq : Prod.mk v ⁻¹' A = {v k} := by ext y; simp [A,eq_comm]
        rw [hEq,measure_singleton])
  have h := infinitePi_fresh_coordinate_avoids_null_sections
    (fun _ : I => fairBinaryRealMeasure) S j
    (by simpa only [S,mem_singleton_iff] using Ne.symm hij) hA hNull
  apply ae_iff.mpr
  simpa [A,S,k] using h

end
end LeanPapers.DirectSums.Risk
