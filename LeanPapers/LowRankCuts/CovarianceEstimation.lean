import LeanPapers.LowRankCuts.Median
import LeanPapers.LowRankCuts.CovarianceGeometry

/-!
Finite shared-sample covariance estimation. Entry failures may be dependent:
the Frobenius confidence bound uses a union bound over entries.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

variable {X Y I Ω : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype Ω]

theorem eventMass_exists_le_sum (p : I → Ω → Prop) :
    eventMass (fun z => ∃ i, p i z) ≤ ∑ i, eventMass (p i) := by
  classical
  unfold eventMass
  rw [← average_fintype_sum]
  apply average_mono
  intro z
  have hn (j : I) : 0 ≤ indicator (p j) z := by
    unfold indicator
    split_ifs <;> norm_num
  by_cases h : ∃ i, p i z
  · obtain ⟨i, hi⟩ := h
    have hsingle := Finset.single_le_sum (f := fun i => indicator (p i) z)
      (fun j _ => hn j) (Finset.mem_univ i)
    change indicator (p i) z ≤ _ at hsingle
    rwa [show indicator (fun z => ∃ j, p j z) z = indicator (p i) z by
      simp [indicator, hi, show ∃ j, p j z from ⟨i, hi⟩]]
  · rw [show indicator (fun z => ∃ j, p j z) z = 0 by simp [indicator, h]]
    exact Finset.sum_nonneg fun j _ => hn j

def symmetricSharedSuffix (g : X × Y → ℝ) (φ ψ : X → ℝ) (z : Y × (X × X)) : ℝ :=
  (sharedSuffixSample g φ ψ z + sharedSuffixSample g ψ φ z) / 2

omit [Fintype X] [Fintype Y] in
theorem symmetricSharedSuffix_swap (g : X × Y → ℝ) (φ ψ : X → ℝ) :
    symmetricSharedSuffix g φ ψ = symmetricSharedSuffix g ψ φ := by
  funext z
  unfold symmetricSharedSuffix
  rw [add_comm]

theorem average_symmetricSharedSuffix (g : X × Y → ℝ) (φ ψ : X → ℝ) :
    average (symmetricSharedSuffix g φ ψ) = covarianceEntry g φ ψ := by
  unfold symmetricSharedSuffix
  simp_rw [div_eq_mul_inv]
  rw [average_mul_const, average_add, average_sharedSuffixSample, average_sharedSuffixSample,
    covariance_symmetric g ψ φ]
  ring

theorem symmetricSharedSuffix_secondMoment [Nonempty Y] {g : X × Y → ℝ} (hg : IsBounded g)
    {φ ψ : X → ℝ} (hφ : l2Sq φ = 1) (hψ : l2Sq ψ = 1) :
    l2Sq (symmetricSharedSuffix g φ ψ) ≤ 1 := by
  let p := sharedSuffixSample g φ ψ
  let q := sharedSuffixSample g ψ φ
  have h₁ : l2Sq p ≤ 1 := unit_secondMoment_sharedSuffixSample hg hφ hψ
  have h₂ : l2Sq q ≤ 1 := unit_secondMoment_sharedSuffixSample hg hψ hφ
  have hp (z : Y × (X × X)) : symmetricSharedSuffix g φ ψ z ^ 2 ≤
      (p z ^ 2 + q z ^ 2) * (1 / 2) := by
    change ((p z + q z) / 2) ^ 2 ≤ _
    nlinarith [sq_nonneg (p z - q z)]
  have h := average_mono hp
  rw [average_mul_const, average_add] at h
  change l2Sq (symmetricSharedSuffix g φ ψ) ≤ (l2Sq p + l2Sq q) * (1 / 2) at h
  linarith

theorem frobenius_le_of_entry_bound (M : Matrix I I ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, |M i j| ≤ t) : frobenius M ≤ (Fintype.card I : ℝ) * t := by
  unfold frobenius frobeniusSquared
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _p : I × I, t ^ 2 := by
      apply Finset.sum_le_sum
      intro p _
      rw [← sq_abs (M p.1 p.2)]
      exact (sq_le_sq₀ (abs_nonneg _) ht).mpr (h p.1 p.2)
    _ = _ := by
      simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
      ring

def covarianceMedian (g : X × Y → ℝ) (φ : I → X → ℝ) (m b : ℕ)
    (z : Samples (Samples (Y × (X × X)) m) b) : Matrix I I ℝ :=
  fun i j => medianOfMeans (symmetricSharedSuffix g (φ i) (φ j)) m b z

omit [Fintype X] [Fintype Y] [Fintype I] in
theorem covarianceMedian_symm (g : X × Y → ℝ) (φ : I → X → ℝ) (m b : ℕ)
    (z : Samples (Samples (Y × (X × X)) m) b) (i j : I) :
    covarianceMedian g φ m b z i j = covarianceMedian g φ m b z j i := by
  unfold covarianceMedian
  rw [symmetricSharedSuffix_swap g (φ i) (φ j)]

theorem covarianceMedian_frobenius_confidence [DecidableEq I] [Nonempty X] [Nonempty Y]
    (g : X × Y → ℝ) (hg : IsBounded g) (φ : I → X → ℝ) (hφ : UniformON φ)
    {m b : ℕ} (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hsize : 64 / t ^ 2 ≤ (m : ℝ)) :
    eventMass (fun z => (Fintype.card I : ℝ) * (t / 2) <
      frobenius (covarianceMedian g φ m b z - covarianceMatrix g φ)) ≤
        (Fintype.card I : ℝ) ^ 2 * (19 / 32 : ℝ) ^ b := by
  classical
  let bad (p : I × I) (z : Samples (Samples (Y × (X × X)) m) b) :=
    t / 2 < |covarianceMedian g φ m b z p.1 p.2 - covarianceMatrix g φ p.1 p.2|
  have hunit (i : I) : l2Sq (φ i) = 1 := by
    have h := hφ i i
    simpa only [if_pos rfl, l2Sq, correlation, pow_two] using h
  have hentry (p : I × I) : eventMass (bad p) ≤ (19 / 32 : ℝ) ^ b := by
    have hh := medianOfMeans_failure (symmetricSharedSuffix g (φ p.1) (φ p.2))
      (symmetricSharedSuffix_secondMoment hg (hunit p.1) (hunit p.2)) hm hb ht hsize
    rwa [average_symmetricSharedSuffix] at hh
  have hbad : eventMass (fun z => (Fintype.card I : ℝ) * (t / 2) <
      frobenius (covarianceMedian g φ m b z - covarianceMatrix g φ)) ≤
      eventMass (fun z => ∃ p, bad p z) := by
    apply average_mono
    intro z
    unfold indicator
    by_cases h : ∃ p, bad p z
    · rw [if_pos h]
      split_ifs <;> norm_num
    · have hbound := frobenius_le_of_entry_bound (covarianceMedian g φ m b z -
          covarianceMatrix g φ) (show 0 ≤ t / 2 by positivity) (fun i j =>
        le_of_not_gt (fun hij => h ⟨(i, j), hij⟩))
      simp [h, not_lt.mpr hbound]
  calc
    _ ≤ eventMass (fun z => ∃ p, bad p z) := hbad
    _ ≤ ∑ p, eventMass (bad p) := eventMass_exists_le_sum bad
    _ ≤ ∑ _p : I × I, (19 / 32 : ℝ) ^ b := Finset.sum_le_sum fun p _ => hentry p
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, pow_two]

end

end LeanPapers.LowRankCuts
