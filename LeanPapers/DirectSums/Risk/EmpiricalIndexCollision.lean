import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Uniform

/-! Collision control for finite i.i.d. index samples. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace LeanPapers.DirectSums.Risk

noncomputable section

/-- Uniform independent sampling from M+1 indices yields pairwise distinct
indices except on a set with mass at most k²/(M+1). -/
theorem iid_uniform_fin_injective_mass_lower (k M : ℕ) :
    1 - (k : ℝ)^2 / ((M+1:ℕ):ℝ) ≤
      (Measure.pi (fun _ : Fin k => (PMF.uniformOfFintype (Fin (M+1))).toMeasure)).real
        {e | Function.Injective e} := by
  classical
  let A := Fin (M+1)
  let μ : Measure A := (PMF.uniformOfFintype A).toMeasure
  let Q : Measure (Fin k → A) := Measure.pi (fun _ => μ)
  letI : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let d : ℝ≥0∞ := (M+1:ℕ)
  have hSingleton (a : A) : μ {a} = d⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
    simp [d,A]
  let E (p : Fin k × Fin k × A) : Set (Fin k → A) :=
    if p.1 ≠ p.2.1 then {e | e p.1 = p.2.2 ∧ e p.2.1 = p.2.2} else ∅
  have hE (p : Fin k × Fin k × A) : Q (E p) ≤ d⁻¹*d⁻¹ := by
    rcases p with ⟨i,j,a⟩
    by_cases hij : i = j
    · simp [E,hij]
    · let S : Finset (Fin k) := {i,j}
      let r (v : Fin k) : Set A := if v ∈ S then {a} else univ
      have hRect : E (i,j,a) = Set.pi Set.univ r := by
        ext x
        simp only [E,if_pos hij,mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
        constructor
        · intro h v
          by_cases hv : v ∈ S
          · have hv' : v = i ∨ v = j := by simpa [S] using hv
            change x v ∈ (if v ∈ S then {a} else univ)
            rw [if_pos hv,Set.mem_singleton_iff]
            rcases hv' with rfl | rfl
            · exact h.1
            · exact h.2
          · simp [r,hv]
        · intro h
          exact ⟨by simpa [r,S] using h i,by simpa [r,S] using h j⟩
      rw [hRect,Measure.pi_pi]
      have hFactor (v : Fin k) : μ (r v) = if v ∈ S then d⁻¹ else 1 := by
        by_cases hv : v ∈ S
        · simp [r,hv,hSingleton]
        · simp [r,hv]
      simp_rw [hFactor]
      rw [Finset.prod_ite_mem_eq]
      simp [S,hij,pow_two]
  let Good : Set (Fin k → A) := {e | Function.Injective e}
  have hSub : Goodᶜ ⊆ ⋃ p, E p := by
    intro e he
    have hn : ¬ Function.Injective e := he
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,hne⟩ := hn
    exact Set.mem_iUnion.mpr ⟨(i,j,e i),by simp [E,hne,hij]⟩
  have hBad : Q Goodᶜ ≤ ((k:ℕ):ℝ≥0∞)^2 * d * (d⁻¹*d⁻¹) := by
    calc
      _ ≤ Q (⋃ p, E p) := measure_mono hSub
      _ ≤ ∑ p, Q (E p) := by simpa only [tsum_fintype] using measure_iUnion_le E
      _ ≤ ∑ _p : Fin k × Fin k × A, d⁻¹*d⁻¹ := Finset.sum_le_sum (fun p _ => hE p)
      _ = _ := by simp [A,d,Fintype.card_prod,nsmul_eq_mul,pow_two,mul_assoc]
  have hFinite : ((k:ℕ):ℝ≥0∞)^2 * d * (d⁻¹*d⁻¹) ≠ ⊤ := by
    have hd : d ≠ 0 := by simp [d]
    have hdi := ENNReal.inv_ne_top.mpr hd
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (by simp [d]))
      (ENNReal.mul_ne_top hdi hdi)
  have hBadReal := ENNReal.toReal_mono hFinite hBad
  have hGood : MeasurableSet Good := Good.to_countable.measurableSet
  have hMass := probReal_add_probReal_compl (μ := Q) hGood
  have hReal : ((((k:ℕ):ℝ≥0∞)^2 * d * (d⁻¹*d⁻¹)).toReal) =
      (k:ℝ)^2 / ((M+1:ℕ):ℝ) := by
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv, d, ENNReal.toReal_natCast]
    have hD : ((M+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  rw [hReal] at hBadReal
  change 1-(k:ℝ)^2/((M+1:ℕ):ℝ) ≤ Q.real Good
  change Q.real Goodᶜ ≤ _ at hBadReal
  linarith

end
end LeanPapers.DirectSums.Risk
