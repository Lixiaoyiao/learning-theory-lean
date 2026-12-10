import LeanPapers.LowRankCuts.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Degree and missing-mass estimates for the observable graph in Lemma B.9. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Keep the observed pair if its lower estimate is positive and exceeds the
threshold relative to both upper vertex estimates. -/
def observePair (upper : I → ℝ) (lower : I → I → ℝ) (τ : ℝ) (v u : I) : Prop :=
  0 < lower v u ∧ τ * max (upper v) (upper u) ≤ lower v u

def observedNeighbors (upper : I → ℝ) (lower : I → I → ℝ) (τ : ℝ) (v : I) :
    Finset I :=
  (Finset.univ.erase v).filter (observePair upper lower τ v)

/-- The row energy bound controls the maximum degree of the observed graph. -/
theorem observedNeighbors_degree_le {E upper : I → ℝ} {P lower : I → I → ℝ}
    {τ C : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hE₀ : ∀ v, 0 ≤ E v) (hP₀ : ∀ v u, 0 ≤ P v u)
    (hE : ∀ v, E v ≤ upper v) (hP : ∀ v u, lower v u ≤ P v u)
    (hrow : ∀ v, (∑ u ∈ Finset.univ.erase v, P v u) ≤ C * E v)
    (v : I) :
    ((observedNeighbors upper lower τ v).card : ℝ) ≤ C / τ := by
  let N := observedNeighbors upper lower τ v
  have hsub : N ⊆ Finset.univ.erase v := Finset.filter_subset _ _
  have hsum : (∑ u ∈ N, P v u) ≤ C * E v :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hP₀ v u)).trans (hrow v)
  by_cases hzero : E v = 0
  · have hN : N = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hp : 0 < lower v u := (Finset.mem_filter.mp hu).2.1
      have hl := Finset.single_le_sum (s := N) (f := P v) (fun w _ => hP₀ v w) hu
      rw [hzero, mul_zero] at hsum
      exact (not_lt_of_ge (hl.trans hsum)) (hp.trans_le (hP v u))
    change (N.card : ℝ) ≤ C / τ
    simp [hN, div_nonneg hC hτ.le]
  · have hv : 0 < E v := lt_of_le_of_ne (hE₀ v) (Ne.symm hzero)
    have hl : (N.card : ℝ) * (τ * E v) ≤ C * E v := by
      calc
        _ = ∑ _u ∈ N, τ * E v := by simp [nsmul_eq_mul]
        _ ≤ ∑ u ∈ N, P v u := by
          apply Finset.sum_le_sum
          intro u hu
          have ht : τ * max (upper v) (upper u) ≤ lower v u := (Finset.mem_filter.mp hu).2.2
          exact (mul_le_mul_of_nonneg_left ((hE v).trans (le_max_left _ _)) hτ.le).trans
            (ht.trans (hP v u))
        _ ≤ C * E v := hsum
    apply (le_div_iff₀ hτ).mpr
    exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using hl) hv

omit [Fintype I] [DecidableEq I] in
/-- One missed pair costs its thresholded vertex mass and the estimation slack. -/
theorem missedPair_le {E upper : I → ℝ} {P lower : I → I → ℝ}
    {τ η : ℝ} (hτ : 0 ≤ τ)
    (hE₀ : ∀ v, 0 ≤ E v) (hEn : ∀ v, E v ≤ upper v) (hEp : ∀ v, upper v ≤ E v + 2*η)
    (hLp : ∀ v u, P v u ≤ lower v u + 2*η)
    (v u : I) (hmiss : ¬observePair upper lower τ v u) :
    P v u ≤ τ * (E v + E u) + 2 * η * (1 + τ) := by
  have hl : lower v u ≤ τ * max (upper v) (upper u) := by
    by_cases h : 0 < lower v u
    · exact le_of_not_ge (fun hh => hmiss ⟨h, hh⟩)
    · exact (le_of_not_gt h).trans
        (mul_nonneg hτ (((hE₀ v).trans (hEn v)).trans (le_max_left _ _)))
  have hmax : max (upper v) (upper u) ≤ E v + E u + 2*η := by
    apply max_le
    · linarith [hEp v, hE₀ u]
    · linarith [hEp u, hE₀ v]
  have hp : P v u ≤ τ * (E v + E u + 2*η) + 2*η :=
    (hLp v u).trans (add_le_add (hl.trans (mul_le_mul_of_nonneg_left hmax hτ)) le_rfl)
  convert hp using 1
  ring

private theorem sum_projected_weight_le (M : Finset (I × I)) (f : I × I → I)
    (E : I → ℝ) (d : ℕ) (hE₀ : ∀ v, 0 ≤ E v)
    (hdeg : ∀ v, (M.filter (fun p => f p = v)).card ≤ d) :
    (∑ p ∈ M, E (f p)) ≤ (d : ℝ) * ∑ v, E v := by
  classical
  calc
    _ = ∑ v, ((M.filter (fun p => f p = v)).card : ℝ) * E v := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset I))
        (fun p _ => Finset.mem_univ (f p))]
      apply Finset.sum_congr rfl
      intro v _
      calc
        _ = ∑ _p ∈ M.filter (fun p => f p = v), E v := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun v _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v) (hE₀ v))

/-- Applying the missed-pair estimate to all directed incidences of a graph.
An undirected edge may be counted twice without weakening the claimed bound. -/
theorem missedPairs_mass_bound (M : Finset (I × I)) {E upper : I → ℝ}
    {P lower : I → I → ℝ} {τ η : ℝ} {d : ℕ}
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hη : 0 ≤ η)
    (hE₀ : ∀ v, 0 ≤ E v) (hEn : ∀ v, E v ≤ upper v) (hEp : ∀ v, upper v ≤ E v + 2*η)
    (hLp : ∀ v u, P v u ≤ lower v u + 2*η)
    (hmiss : ∀ p ∈ M, ¬observePair upper lower τ p.1 p.2)
    (hleft : ∀ v, (M.filter (fun p => p.1 = v)).card ≤ d)
    (hright : ∀ v, (M.filter (fun p => p.2 = v)).card ≤ d) :
    (∑ p ∈ M, P p.1 p.2) ≤ 2 * τ * d * (∑ v, E v) + 4 * η * M.card := by
  have hsum := Finset.sum_le_sum (s := M) (fun p hp =>
    missedPair_le hτ hE₀ hEn hEp hLp p.1 p.2 (hmiss p hp))
  have hl := sum_projected_weight_le M Prod.fst E d hE₀ hleft
  have hr := sum_projected_weight_le M Prod.snd E d hE₀ hright
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hbound := mul_le_mul_of_nonneg_left (add_le_add hl hr) hτ
  have hconst : 2*η*(1+τ) ≤ 4*η := by
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hτ₁)]
  have htail := mul_le_mul_of_nonneg_left hconst (Nat.cast_nonneg M.card : (0 : ℝ) ≤ M.card)
  nlinarith

end
end LeanPapers.LowRankCuts




