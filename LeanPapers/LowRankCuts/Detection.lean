import LeanPapers.LowRankCuts.Basic

/-!
# Appendix G: detector hybrids

The averaged signal gives the acceptance difference divided by the number of
queries. The theorem below writes the equivalent unnormalized difference.
-/

namespace LeanPapers.LowRankCuts

noncomputable section

open scoped BigOperators

/-- Acceptance probability for a fresh sign of specified conditional mean. -/
def forcedAcceptance (mean plus minus : ℝ) : ℝ :=
  ((1 + mean) * plus + (1 - mean) * minus) / 2

theorem one_label_hybrid_difference (mean plus minus : ℝ) :
    forcedAcceptance mean plus minus - forcedAcceptance 0 plus minus =
      mean * ((plus - minus) / 2) := by
  unfold forcedAcceptance
  ring

/-- Integrating the forced-label effect against transcripts and query locations. -/
theorem one_round_signal {Ω H : Type*} [Fintype Ω] [Nonempty Ω] [Fintype H]
    (g : Ω → ℝ) (history : H → ℝ) (location plus minus : H → Ω → ℝ) :
    (∑ h, history h * ∑ z, location h z *
      (forcedAcceptance (g z) (plus h z) (minus h z) -
        forcedAcceptance 0 (plus h z) (minus h z))) =
    correlation g (fun z => (Fintype.card Ω : ℝ) *
      ∑ h, history h * location h z * ((plus h z - minus h z) / 2)) := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let diff (h : H) (z : Ω) := (plus h z - minus h z) / 2
  simp_rw [one_label_hybrid_difference]
  calc
    _ = ∑ h : H, ∑ z : Ω, g z * (history h * location h z * diff h z) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun z _ => ?_))
      dsimp [diff]
      ring
    _ = ∑ z : Ω, ∑ h : H, g z * (history h * location h z * diff h z) := Finset.sum_comm
    _ = ∑ z : Ω, g z * ∑ h : H, history h * location h z * diff h z := by
      simp_rw [Finset.mul_sum]
    _ = _ := by
      unfold correlation average
      simp_rw [← mul_left_comm (Fintype.card Ω : ℝ), ← Finset.mul_sum]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem likelihood_clipping_loss {ℓ T : ℝ} (hT : 0 < T) :
    ℓ - min ℓ T ≤ ℓ ^ 2 / T := by
  by_cases h : ℓ ≤ T
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right (le_of_not_ge h), le_div_iff₀ hT]
    have h' : T ≤ ℓ := le_of_not_ge h
    nlinarith [sq_nonneg (ℓ - T), mul_nonneg hT.le (sub_nonneg.mpr h')]

theorem telescoping_hybrids (a : ℕ → ℝ) (q : ℕ) :
    (∑ i ∈ Finset.range q, (a (i + 1) - a i)) = a q - a 0 := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem correlation_sum_prefix {Ω : Type*} [Fintype Ω] (g : Ω → ℝ)
    (signals : ℕ → Ω → ℝ) (q : ℕ) :
    correlation g (fun z => ∑ i ∈ Finset.range q, signals i z) =
      ∑ i ∈ Finset.range q, correlation g (signals i) := by
  unfold correlation average
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Each per-round signal represents the acceptance change from one true-mean label. -/
theorem detector_hybrid_identity {Ω : Type*} [Fintype Ω] (g : Ω → ℝ)
    (a : ℕ → ℝ) (signal : ℕ → Ω → ℝ) {q : ℕ} (hq : 0 < q)
    (hround : ∀ i < q, a (i + 1) - a i = correlation g (signal i)) :
    a q - a 0 =
      (q : ℝ) * correlation g (fun z => (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, signal i z) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hp : correlation g (fun z => (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, signal i z) =
      (q : ℝ)⁻¹ * correlation g (fun z => ∑ i ∈ Finset.range q, signal i z) := by
    unfold correlation
    rw [← average_const_mul]
    congr 1
    funext z
    ring
  rw [hp, correlation_sum_prefix, ← mul_assoc, mul_inv_cancel₀ hq', one_mul, ← telescoping_hybrids]
  exact Finset.sum_congr rfl fun i hi => hround i (Finset.mem_range.mp hi)

/-- Two queries, acceptance on two positive signs, and both true means equal one. -/
theorem two_query_hybrid_normalization :
    let a : ℕ → ℝ := fun i => (1 / 2) ^ (2 - i)
    a 2 - a 0 = 3 / 4 ∧ ((a 1 - a 0) + (a 2 - a 1)) / 2 = 3 / 8 := by
  norm_num

end

end LeanPapers.LowRankCuts
