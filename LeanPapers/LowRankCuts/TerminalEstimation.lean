import LeanPapers.LowRankCuts.CovarianceEstimation
import LeanPapers.LowRankCuts.BoostingProbability

/-! The final coefficient-estimation event in Appendix A.3. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

noncomputable section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I]

omit [Nonempty Ω] in
theorem unit_feature_sample_secondMoment {g φ : Ω → ℝ} (hg : IsBounded g) (hφ : l2Sq φ = 1) :
    l2Sq (fun x => g x * φ x) ≤ 1 := by
  rw [← hφ]
  apply average_mono
  intro x
  have h := pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2
  rw [sq_abs, one_pow] at h
  rw [mul_pow]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg (φ x))

def terminalMedian (g : Ω → ℝ) (φ : I → Ω → ℝ) (m b : ℕ)
    (z : Samples (Samples Ω m) b) (i : I) : ℝ :=
  medianOfMeans (fun x => g x * φ i x) m b z

theorem terminalMedian_confidence [DecidableEq I]
    (g : Ω → ℝ) (hg : IsBounded g) (φ : I → Ω → ℝ) (hφ : UniformON φ)
    {m b : ℕ} (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t) (hc : 64 / t ^ 2 ≤ (m : ℝ)) :
    eventMass (fun z => (Fintype.card I : ℝ) * (t / 2) ^ 2 <
      ∑ i, (correlation g (φ i) - terminalMedian g φ m b z i) ^ 2) ≤
        (Fintype.card I : ℝ) * (19 / 32 : ℝ) ^ b := by
  let bad (i : I) (z : Samples (Samples Ω m) b) :=
    t / 2 < |terminalMedian g φ m b z i - correlation g (φ i)|
  have hφ' (i : I) : l2Sq (φ i) = 1 := by
    have hi := hφ i i
    simpa only [if_pos rfl, l2Sq, correlation, pow_two] using hi
  have hsub : (eventMass (fun z => (Fintype.card I : ℝ) * (t / 2) ^ 2 <
      ∑ i, (correlation g (φ i) - terminalMedian g φ m b z i) ^ 2)) ≤
        eventMass (fun z => ∃ i, bad i z) := by
    apply eventMass_mono
    intro z hfail
    by_contra hn
    have hh : ∀ i, |terminalMedian g φ m b z i - correlation g (φ i)| ≤ t / 2 :=
      fun i => le_of_not_gt (fun hi => hn ⟨i, hi⟩)
    have hterm (i : I) : (correlation g (φ i) - terminalMedian g φ m b z i) ^ 2 ≤ (t / 2) ^ 2 := by
      have hu := pow_le_pow_left₀ (abs_nonneg _) (hh i) 2
      rw [sq_abs] at hu
      linarith
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hterm i)
    have he : ∑ _i : I, (t / 2) ^ 2 = (Fintype.card I : ℝ) * (t / 2) ^ 2 := by
      simp [nsmul_eq_mul]
    rw [he] at hs
    exact (not_lt_of_ge hs) hfail
  calc
    _ ≤ eventMass (fun z => ∃ i, bad i z) := hsub
    _ ≤ ∑ i, eventMass (bad i) := eventMass_exists_le_sum bad
    _ ≤ ∑ _i : I, (19 / 32 : ℝ) ^ b := by
      apply Finset.sum_le_sum
      intro i _
      exact medianOfMeans_failure (fun x => g x * φ i x)
        (unit_feature_sample_secondMoment hg (hφ' i)) hm hb ht hc
    _ = _ := by simp [nsmul_eq_mul]

theorem terminal_coefficients_bounded (g : Ω → ℝ) (hg : IsBounded g)
    (φ : Ω → ℝ) (hφ : l2Sq φ = 1) : |correlation g φ| ≤ 1 := by
  have h : l2Sq g ≤ 1 := by
    unfold l2Sq
    rw [← average_const (Ω := Ω) (1 : ℝ)]
    apply average_mono
    intro z
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
  have h₁ : l2Norm g ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [one_pow] using h⟩
  have h₂ : l2Norm φ = 1 := by simp [l2Norm, hφ]
  exact (abs_correlation_le g φ).trans (by simpa only [h₂, mul_one] using h₁)

theorem terminal_clip_error_le {truth before : ℝ} (htruth : |truth| ≤ 1) :
    |clip before - truth| ≤ |before - truth| := by
  simpa only [clip_of_abs_le_one htruth] using abs_clip_sub_clip_le before truth

end

end LeanPapers.LowRankCuts
