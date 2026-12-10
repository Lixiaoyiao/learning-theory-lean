import LeanPapers.DirectSums.Risk.RationalIteratedRiskCuts
import Mathlib.MeasureTheory.Function.Floor

/-! Finite probability sums for the exact cuts of a rule's expected accuracy. -/

namespace LeanPapers.DirectSums.Risk.FinitePrior

open MeasureTheory Set CountablySupported
open scoped Classical

noncomputable section

variable {S : Type*} [MeasurableSpace S]

/-- The probability-weighted sum of the lower endpoints of the grid cells. -/
def probabilityGridSum (μ : Measure S) (f : S → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), ((j:ℝ)/(m:ℝ)) * μ.real {s | ⌊(m:ℝ)*f s⌋₊ = j}

theorem probabilityGridSum_integral_bounds (μ : Measure S) [IsProbabilityMeasure μ]
    (f : S → ℝ) (hf : AEMeasurable f μ) (hUnit : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    {m : ℕ} (hm : 0 < m) :
    probabilityGridSum μ f m ≤ (∫ s, f s ∂μ) ∧ (∫ s, f s ∂μ) ≤ probabilityGridSum μ f m + 1/(m:ℝ) := by
  let k (s : S) : ℕ := ⌊(m:ℝ)*f s⌋₊
  let A (j : ℕ) : Set S := {s | k s = j}
  let g (s : S) : ℝ := (k s : ℝ)/(m:ℝ)
  have hM : 0 < (m:ℝ) := by exact_mod_cast hm
  have hkB (s : S) : k s ≤ m := by
    have hmul : (m:ℝ)*f s ≤ (m:ℝ) := mul_le_of_le_one_right hM.le (hUnit s).2
    simpa only [Nat.floor_natCast] using Nat.floor_mono hmul
  have hkM : AEMeasurable k μ :=
    measurable_id.nat_floor.comp_aemeasurable (aemeasurable_const.mul hf)
  have hA (j : ℕ) : NullMeasurableSet (A j) μ := hkM.nullMeasurable (measurableSet_singleton j)
  have hgLo (s : S) : g s ≤ f s := (div_le_iff₀ hM).mpr (by
    simpa only [k,mul_comm] using Nat.floor_le (mul_nonneg hM.le (hUnit s).1))
  have hgHi (s : S) : f s ≤ g s + 1/(m:ℝ) := by
    rw [show g s + 1/(m:ℝ) = ((k s:ℝ)+1)/(m:ℝ) from (add_div _ _ _).symm]
    exact (le_div_iff₀ hM).mpr (by simpa only [k,mul_comm] using (Nat.lt_floor_add_one ((m:ℝ)*f s)).le)
  have hCast : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
  have hgMeas : AEMeasurable g μ := (hCast.comp_aemeasurable hkM).div aemeasurable_const
  have hgInt : Integrable g μ := integrable_unit_bounded hgMeas.aestronglyMeasurable
    (fun s => ⟨div_nonneg (Nat.cast_nonneg _) hM.le,(hgLo s).trans (hUnit s).2⟩)
  have hfInt := integrable_unit_bounded hf.aestronglyMeasurable hUnit
  have integral_g : (∫ s, g s ∂μ) = probabilityGridSum μ f m := by
    let u (j : ℕ) : S → ℝ := (A j).indicator (fun _ => (j:ℝ)/(m:ℝ))
    have hEq (s : S) : (∑ j ∈ Finset.range (m+1), u j s) = g s := by
      rw [Finset.sum_eq_single_of_mem (k s) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hkB s)))]
      · exact indicator_of_mem (show s ∈ A (k s) from rfl) _
      · intro j _ hj
        exact indicator_of_notMem (show s ∉ A j from Ne.symm hj) _
    have hInt (j : ℕ) : Integrable (u j) μ :=
      (integrable_const ((j:ℝ)/(m:ℝ))).integrableOn.integrable_indicator₀ (hA j)
    have hMass (j : ℕ) : (∫ s, u j s ∂μ) = ((j:ℝ)/(m:ℝ)) * μ.real (A j) := by
      change (∫ s, (A j).indicator (fun _ => (j:ℝ)/(m:ℝ)) s ∂μ) = _
      rw [integral_indicator₀ (hA j)]
      simp [integral_const,measureReal_def,mul_comm]
    change (∫ s, g s ∂μ) = ∑ j ∈ Finset.range (m+1), _
    rw [← funext hEq,integral_finset_sum _ (fun j _ => hInt j)]
    exact Finset.sum_congr rfl (fun j _ => hMass j)
  constructor
  · rw [← integral_g]
    exact integral_mono hgInt hfInt hgLo
  · calc (∫ s, f s ∂μ) ≤ ∫ s, g s + 1/(m:ℝ) ∂μ :=
        integral_mono hfInt (hgInt.add (integrable_const (1/(m:ℝ)))) hgHi
      _ = _ := by rw [integral_add hgInt (integrable_const (1/(m:ℝ))),integral_g,integral_const,probReal_univ,one_smul]

variable {I X A Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Both strict cuts of exact test-first accuracy can be checked by finite
probability sums on training sections. The mesh error is explicit. -/
theorem diracRule_accuracy_iff_gridCuts (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) (label : S × X → I → Y) (d : S × X → A → Y)
    (hd : IteratedAdmissible μ D obs label (diracRule d)) (t : I) (a : ℝ) :
    let f := fun s => D.real (decisionSuccessSection obs label d t s)
    (a < iteratedAccuracy μ D obs label (diracRule d) t ↔ ∃ m : ℕ, 0 < m ∧ a < probabilityGridSum μ f m) ∧
    (iteratedAccuracy μ D obs label (diracRule d) t < a ↔
      ∃ m : ℕ, 0 < m ∧ probabilityGridSum μ f m + 1/(m:ℝ) < a) := by
  dsimp only
  rw [diracRule_iteratedAccuracy_eq_sectionMeasure μ D obs label d hd t]
  let f := fun s => D.real (decisionSuccessSection obs label d t s)
  have hf := ((diracRule_iteratedAdmissible_iff_sections μ D obs label d).mp hd t).2
  have hGrid (n : ℕ) (hm : 0 < n) := probabilityGridSum_integral_bounds μ f hf
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) hm
  constructor
  · constructor
    · intro h
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      have hb := (hGrid (m+1) (Nat.succ_pos _)).2
      have hGap : 1/((m+1:ℕ):ℝ) < (∫ s, f s ∂μ) - a := by simpa only [Nat.cast_add,Nat.cast_one] using hm
      exact ⟨m+1,Nat.succ_pos _,by linarith⟩
    · rintro ⟨m,hm,h⟩
      exact h.trans_le (hGrid m hm).1
  · constructor
    · intro h
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      have hb := (hGrid (m+1) (Nat.succ_pos _)).1
      have hGap : 1/((m+1:ℕ):ℝ) < a - (∫ s, f s ∂μ) := by simpa only [Nat.cast_add,Nat.cast_one] using hm
      exact ⟨m+1,Nat.succ_pos _,by linarith⟩
    · rintro ⟨m,hm,h⟩
      exact (hGrid m hm).2.trans_lt h

omit [MeasurableSingletonClass Y] in
/-- The admissibility condition written using only completed test sections
and measurable functions of their probabilities. -/
def SectionDecisionAdmissible (μ : Measure S) (D : Measure X) (obs : S × X → I → A)
    (label : S × X → I → Y) (d : S × X → A → Y) : Prop :=
  ∀ t, (∀ᵐ s ∂μ, NullMeasurableSet (decisionSuccessSection obs label d t s) D) ∧
    AEMeasurable (fun s => D.real (decisionSuccessSection obs label d t s)) μ

/-- The uniform upper cut of risk admits a formulation in finite sums of
section probabilities, with no integration operator in the cut. -/
theorem iteratedRiskUpperCut_iff_sectionGrid (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) (label : S × X → I → Y) (u : ℚ) :
    IteratedRiskUpperCut μ D obs label u ↔
      ∃ q : ℚ, q < u ∧ ∃ d : S × X → A → Y, SectionDecisionAdmissible μ D obs label d ∧
        ∀ (t : I) (m : ℕ), 0 < m → 1-(q:ℝ) ≤ probabilityGridSum μ
          (fun s => D.real (decisionSuccessSection obs label d t s)) m + 1/(m:ℝ) := by
  constructor
  · rintro ⟨q,hq,d,hd,hErr⟩
    refine ⟨q,hq,d,(diracRule_iteratedAdmissible_iff_sections μ D obs label d).mp hd,fun t m hm => ?_⟩
    apply le_of_not_gt
    intro hSmall
    have hAcc := (diracRule_accuracy_iff_gridCuts μ D obs label d hd t (1-(q:ℝ))).2.mpr ⟨m,hm,hSmall⟩
    linarith [hErr t]
  · rintro ⟨q,hq,d,hd,hGrid⟩
    have hAdm := (diracRule_iteratedAdmissible_iff_sections μ D obs label d).mpr hd
    refine ⟨q,hq,d,hAdm,fun t => ?_⟩
    apply le_of_not_gt
    intro hErr
    have hAcc : iteratedAccuracy μ D obs label (diracRule d) t < 1-(q:ℝ) := by linarith
    obtain ⟨m,hm,hSmall⟩ := (diracRule_accuracy_iff_gridCuts μ D obs label d hAdm t (1-(q:ℝ))).2.mp hAcc
    exact hSmall.not_ge (hGrid t m hm)

/-- The lower cut supplies a target and a finite grid for every admissible
deterministic rule. -/
theorem iteratedRiskLowerCut_iff_sectionGrid (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) (label : S × X → I → Y) (l : ℚ) :
    IteratedRiskLowerCut μ D obs label l ↔
      ∃ q : ℚ, l < q ∧ ∀ d : S × X → A → Y, SectionDecisionAdmissible μ D obs label d →
        ∃ (t : I) (m : ℕ), 0 < m ∧ probabilityGridSum μ
          (fun s => D.real (decisionSuccessSection obs label d t s)) m + 1/(m:ℝ) < 1-(q:ℝ) := by
  constructor
  · rintro ⟨q,hq,hRule⟩
    refine ⟨q,hq,fun d hd => ?_⟩
    have hAdm := (diracRule_iteratedAdmissible_iff_sections μ D obs label d).mpr hd
    obtain ⟨t,hErr⟩ := hRule d hAdm
    exact ⟨t,(diracRule_accuracy_iff_gridCuts μ D obs label d hAdm t (1-(q:ℝ))).2.mp (by linarith)⟩
  · rintro ⟨q,hq,hRule⟩
    refine ⟨q,hq,fun d hd => ?_⟩
    have hSections := (diracRule_iteratedAdmissible_iff_sections μ D obs label d).mp hd
    obtain ⟨t,hGrid⟩ := hRule d hSections
    have hAcc := (diracRule_accuracy_iff_gridCuts μ D obs label d hd t (1-(q:ℝ))).2.mpr hGrid
    exact ⟨t,by linarith⟩

end
end LeanPapers.DirectSums.Risk.FinitePrior
