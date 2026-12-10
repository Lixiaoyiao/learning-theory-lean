import LeanPapers.DirectSums.Risk.OneInclusion
import LeanPapers.DirectSums.Risk.RepeatedLower

/-! Finite discrete distribution-free realizable direct sums. -/

open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

theorem ratio_max_eq_min {m n : ℕ} (hn : 0 < n) :
    (m : ℝ) / (max m n : ℕ) = min 1 ((m : ℝ) / (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by positivity
  rcases le_total m n with h | h
  · have h' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    rw [max_eq_right h, min_eq_right ((div_le_one₀ hn').mpr h')]
  · have h' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    rw [max_eq_left h, min_eq_left ((one_le_div₀ hn').mpr h'), div_self (ne_of_gt (hn'.trans_le h'))]

theorem truncation_double_le (u v : ℝ) (h : u ≤ 2 * v) : min 1 u ≤ 2 * min 1 v := by
  by_cases h' : v ≤ 1
  · rw [min_eq_right h']
    exact (min_le_right _ _).trans h
  · rw [min_eq_left (le_of_not_ge h'), mul_one]
    exact (min_le_left _ _).trans (by norm_num)

/-- Every nonempty class on a finite domain has an attained finite DS dimension. -/
theorem exists_finite_ds_dimension {X Y : Type*} [Fintype X]
    {H : Set (X → Y)} (hH : H.Nonempty) : ∃ d : ℕ, DS.Exact H 1 d := by
  classical
  obtain ⟨f, hf⟩ := hH
  let row : Fin 0 → Y := Fin.elim0
  have hz : DS.HasDim H 1 0 := by
    refine ⟨⟨Fin.elim0, fun i => i.elim0⟩, {row}, ⟨⟨row, Finset.mem_singleton_self row⟩, ?_⟩, ?_⟩
    · intro a ha i
      exact i.elim0
    · intro a ha
      exact ⟨f, hf, fun i => i.elim0⟩
  let d := Nat.findGreatest (DS.HasDim H 1) (Fintype.card X)
  refine ⟨d, Nat.findGreatest_spec (Nat.zero_le _) hz, ?_⟩
  intro j hj
  exact Nat.le_findGreatest (DS.atMost_card_domain H 1 j hj) hj

/-- When the exceptional identification property fails, repeated realizable risk
has order `min(1,r*d/n)` with explicit universal constants in the finite discrete model. -/
theorem distributionFreeRealizableRisk_power_rate_of_agree_disagree
    {X Y : Type*} [Fintype X] [Fintype Y] {H : Set (X → Y)} {d n r : ℕ}
    (hD : DS.Exact H 1 d) {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H)
    (anchor varied : X) (hEq : f anchor = g anchor) (hNe : f varied ≠ g varied)
    (hn : 0 < n) (hr : 0 < r) :
    (1 / 16 : ℝ) * min 1 ((r : ℝ) * (d : ℝ) / (n : ℝ)) ≤
      distributionFreeRealizableRisk (conceptPower H r) n ∧
    distributionFreeRealizableRisk (conceptPower H r) n ≤
      min 1 ((r : ℝ) * (d : ℝ) / (n : ℝ)) := by
  letI : Nonempty X := ⟨anchor⟩
  letI : Nonempty Y := ⟨f anchor⟩
  have hn' : 0 < (n : ℝ) := by positivity
  have hbase : distributionFreeRealizableRisk H n ≤ (d : ℝ) / (n : ℝ) := by
    refine (distributionFreeRealizableRisk_le_ds_div_succ ⟨f, hf⟩ hD.2 n).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hn' (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
  constructor
  · by_cases hd : 2 ≤ d
    · let m := d - 1
      have hm : 0 < m := by dsimp [m]; omega
      have he : m + 1 = d := by dsimp [m]; omega
      have hc : DS.HasDim H 1 (m + 1) := by rw [he]; exact hD.1
      have hlow := distributionFreeRealizableRisk_power_lower_of_hasDim (n := n) hm hr hc
      have hscaled : (1 / 8 : ℝ) * min 1 (((r * m : ℕ) : ℝ) / (n : ℝ)) ≤
          distributionFreeRealizableRisk (conceptPower H r) n := by
        rw [← ratio_max_eq_min (m := r * m) hn]
        convert hlow using 1
        ring
      have hdim : (d : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast (show d ≤ 2 * m by omega)
      have harg : (r : ℝ) * (d : ℝ) / (n : ℝ) ≤ 2 * (((r * m : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← mul_div_assoc, Nat.cast_mul]
        refine div_le_div_of_nonneg_right ?_ hn'.le
        have := mul_le_mul_of_nonneg_left hdim (show 0 ≤ (r : ℝ) by positivity)
        nlinarith
      have hb := truncation_double_le _ _ harg
      linarith
    · have hlow := distributionFreeRealizableRisk_power_lower_of_agree_disagree hf hg anchor varied hEq hNe n r hr
      have hscaled : (1 / 8 : ℝ) * min 1 ((r : ℝ) / (n : ℝ)) ≤
          distributionFreeRealizableRisk (conceptPower H r) n := by
        rw [← ratio_max_eq_min (m := r) hn]
        convert hlow using 1
        ring
      have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd' (show 0 ≤ (r : ℝ) by positivity)) hn'.le
      have hmin := min_le_min_left (1 : ℝ) h
      rw [mul_one] at hmin
      have hnonneg : 0 ≤ min 1 ((r : ℝ) / (n : ℝ)) := le_min zero_le_one (by positivity)
      linarith
  · refine (distributionFreeRealizableRisk_power_upper H ⟨f, hf⟩ n r).trans ?_
    apply min_le_min_left
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hbase (by positivity)

/-- The finite discrete case of the distribution-free realizable direct-sum theorem. -/
theorem distributionFreeRealizableRisk_power_comparison
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (H : Set (X → Y)) (hH : H.Nonempty) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (1 / 16 : ℝ) * min 1 ((r : ℝ) * distributionFreeRealizableRisk H n) ≤
      distributionFreeRealizableRisk (conceptPower H r) n ∧
    distributionFreeRealizableRisk (conceptPower H r) n ≤
      min 1 ((r : ℝ) * distributionFreeRealizableRisk H n) := by
  refine ⟨?_, distributionFreeRealizableRisk_power_upper H hH n r⟩
  by_cases he : ∃ f ∈ H, ∃ g ∈ H, ∃ x, f x = g x ∧ f ≠ g
  · obtain ⟨f, hf, g, hg, x, heq, hne⟩ := he
    have hD : ∃ d, DS.Exact H 1 d := exists_finite_ds_dimension hH
    obtain ⟨d, hd⟩ := hD
    have hy : ∃ y, f y ≠ g y := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨y, hy⟩ := hy
    have hbase := distributionFreeRealizableRisk_le_ds_div_succ hH hd.2 n
    have hbase' : distributionFreeRealizableRisk H n ≤ (d : ℝ) / (n : ℝ) :=
      hbase.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    have hmin : min 1 ((r : ℝ) * distributionFreeRealizableRisk H n) ≤
        min 1 ((r : ℝ) * (d : ℝ) / (n : ℝ)) :=
      min_le_min_left _ (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hbase' (by positivity))
    exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans
      (distributionFreeRealizableRisk_power_rate_of_agree_disagree hd hf hg x y heq hy hn hr).1
  · have hid : ∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g := by
      intro f g hf hg x hx
      by_contra hne
      exact he ⟨f, hf, g, hg, x, hx, hne⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [distributionFreeRealizableRisk_eq_zero_of_identifiable H hH k hid,
      distributionFreeRealizableRisk_identifiable_power H hH k r hid]
    norm_num

end LeanPapers.DirectSums.Risk
