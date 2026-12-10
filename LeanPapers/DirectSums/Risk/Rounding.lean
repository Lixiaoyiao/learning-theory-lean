import LeanPapers.DirectSums.Risk.Bayes

/-! Finite strict-majority rounding for fixed-marginal randomized rules. -/

open scoped BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Θ O Y : Type*} [Fintype O] [Fintype Y] [Nonempty Y]

def strictMajorityLabel (p : Law Y) : Y := by
  classical
  exact if h : ∃ y, 1 / 2 < p.mass y then h.choose else Classical.choice ‹Nonempty Y›

theorem mass_le_half_of_not_majority (p : Law Y) {y : Y} (hy : y ≠ strictMajorityLabel p) :
    p.mass y ≤ 1 / 2 := by
  classical
  unfold strictMajorityLabel at hy
  split at hy
  · rename_i h
    have hsum : p.mass y + p.mass h.choose ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := p.mass) (Finset.subset_univ ({y, h.choose} : Finset Y))
        (fun a _ _ => p.mass_nonneg a)
      have hn : y ∉ ({h.choose} : Finset Y) := fun hm => hy (Finset.mem_singleton.mp hm)
      simpa only [Finset.sum_insert hn, Finset.sum_singleton, p.sum_mass] using hle
    linarith [h.choose_spec]
  · rename_i hn
    exact le_of_not_gt fun h => hn ⟨y, h⟩

/-- For each target, rounding a randomized rule at strict majority at most doubles its loss. -/
theorem strictMajority_accuracy (E : Experiment Θ O Y) (R : Rule O Y) (θ : Θ) :
    2 * accuracy E R θ - 1 ≤
      accuracy E (fun o => Law.point (strictMajorityLabel (R o))) θ := by
  classical
  have h (oy : O × Y) : 2 * (R oy.1).mass oy.2 - 1 ≤
      (Law.point (strictMajorityLabel (R oy.1))).mass oy.2 := by
    by_cases hy : oy.2 = strictMajorityLabel (R oy.1)
    · simp only [Law.point, hy, if_true]
      linarith [(R oy.1).mass_le_one (strictMajorityLabel (R oy.1))]
    · simp only [Law.point, hy, if_false]
      linarith [mass_le_half_of_not_majority (R oy.1) hy]
  have hm := (E θ).expect_mono h
  have hx : (E θ).expect (fun oy => 2 * (R oy.1).mass oy.2 - 1) = 2 * accuracy E R θ - 1 := by
    simp only [accuracy, Law.expect, mul_sub, mul_one, Finset.sum_sub_distrib, (E θ).sum_mass]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  rwa [hx] at hm

def deterministicMinimaxAccuracy (E : Experiment Θ O Y) : ℝ :=
  sSup {a : ℝ | ∃ A : O → Y, ∀ θ, a ≤ accuracy E (fun o => Law.point (A o)) θ}

def deterministicMinimaxRisk (E : Experiment Θ O Y) : ℝ := 1 - deterministicMinimaxAccuracy E

/-- Finite deterministic fixed-marginal risk is at most twice its randomized counterpart. -/
theorem deterministicMinimaxRisk_le_twice [Nonempty Θ] (E : Experiment Θ O Y) :
    deterministicMinimaxRisk E ≤ 2 * minimaxRisk E := by
  suffices h : minimaxAccuracy E ≤ (deterministicMinimaxAccuracy E + 1) / 2 by
    unfold deterministicMinimaxRisk minimaxRisk
    linarith
  unfold minimaxAccuracy
  apply csSup_le
  · exact ⟨0, fun _ => Law.point (Classical.choice ‹Nonempty Y›), fun θ => accuracy_nonneg E _ θ⟩
  · rintro a ⟨R, hR⟩
    have hdet : 2 * a - 1 ≤ deterministicMinimaxAccuracy E := by
      unfold deterministicMinimaxAccuracy
      apply le_csSup
      · refine ⟨1, ?_⟩
        rintro b ⟨A, hA⟩
        exact (hA (Classical.choice ‹Nonempty Θ›)).trans (accuracy_le_one E _ _)
      · refine ⟨fun o => strictMajorityLabel (R o), ?_⟩
        intro θ
        linarith [hR θ, strictMajority_accuracy E R θ]
    linarith

end LeanPapers.DirectSums.Risk
