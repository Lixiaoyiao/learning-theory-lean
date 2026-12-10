import LeanPapers.DirectSums.Risk.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! Exact one-stage minimax calculation in Appendix B's forward prediction game. -/

open scoped BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Y : Type*} [Fintype Y]

/-- Value of a uniform adversary on a set of ordinary labels, after the charge for
the largest individual label mass. -/
def subsetValue (u : Option Y → ℝ) (S : Finset Y) : ℝ :=
  ((∑ y ∈ S, u (some y)) - 1) / (S.card : ℝ)

private def stageCandidates (u : Option Y → ℝ) : Finset ℝ := by
  classical
  exact insert (u none) ((Finset.univ.powerset.filter Finset.Nonempty).image (subsetValue u))

private theorem mem_stageCandidates_neutral (u : Option Y → ℝ) : u none ∈ stageCandidates u := by
  classical
  unfold stageCandidates
  exact Finset.mem_insert_self _ _

/-- The larger of the neutral continuation value and all uniform-subset values. -/
def stageValue (u : Option Y → ℝ) : ℝ :=
  (stageCandidates u).max' ⟨u none, mem_stageCandidates_neutral u⟩

theorem neutral_le_stageValue (u : Option Y → ℝ) : u none ≤ stageValue u :=
  Finset.le_max' _ _ (mem_stageCandidates_neutral u)

theorem subsetValue_le_stageValue (u : Option Y → ℝ) (S : Finset Y) (hS : S.Nonempty) :
    subsetValue u S ≤ stageValue u := by
  classical
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩, rfl⟩)

private theorem stageValue_cases (u : Option Y → ℝ) :
    stageValue u = u none ∨ ∃ S : Finset Y, S.Nonempty ∧ stageValue u = subsetValue u S := by
  classical
  have h : stageValue u ∈ stageCandidates u := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl h
  · obtain ⟨S, hS, he⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨S, (Finset.mem_filter.mp hS).2, he.symm⟩

def stageCharge (p : Law Y) : Option Y → ℝ := fun a => a.elim 0 p.mass

variable [Nonempty Y]

/-- The positive parts above the candidate value fit inside a probability vector. -/
theorem stageValue_achieved (u : Option Y → ℝ) : ∃ p : Law Y,
    ∀ a : Option Y, u a - stageCharge p a ≤ stageValue u := by
  classical
  let t := stageValue u
  let w (y : Y) : ℝ := max 0 (u (some y) - t)
  let S := Finset.univ.filter (fun y => t < u (some y))
  have hsum : (∑ y, w y) = ∑ y ∈ S, (u (some y) - t) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : t < u (some y)
    · simp [w, h, max_eq_right (sub_nonneg.mpr h.le)]
    · simp [w, h, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  have hbound : (∑ y, w y) ≤ 1 := by
    rw [hsum]
    by_cases hS : S.Nonempty
    · have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
      have h := (div_le_iff₀ hcard).mp (subsetValue_le_stageValue u S hS)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      exact zero_le_one
  let y₀ := Classical.choice ‹Nonempty Y›
  let r := 1 - ∑ y, w y
  let p : Law Y :=
    ⟨fun y => w y + if y = y₀ then r else 0,
      fun y => add_nonneg (le_max_left _ _) (by split <;> simp [r, hbound]), by
        rw [Finset.sum_add_distrib]
        simp [r]⟩
  refine ⟨p, ?_⟩
  intro a
  cases a with
  | none => simpa [stageCharge] using neutral_le_stageValue u
  | some y =>
      have hw : u (some y) - t ≤ w y := le_max_right _ _
      have hrest : 0 ≤ (if y = y₀ then r else 0) := by split <;> simp [r, hbound]
      change u (some y) - (w y + if y = y₀ then r else 0) ≤ t
      linarith

omit [Nonempty Y] in
/-- Every rule has a label with loss at least the stage value. -/
theorem stageValue_le_any_rule (u : Option Y → ℝ) (p : Law Y) :
    ∃ a : Option Y, stageValue u ≤ u a - stageCharge p a := by
  classical
  obtain h | ⟨S, hS, h⟩ := stageValue_cases u
  · exact ⟨none, by simp [h, stageCharge]⟩
  · by_contra! hall
    have hsum := Finset.sum_lt_sum_of_nonempty hS (fun y (_ : y ∈ S) => hall (some y))
    have hp : (∑ y ∈ S, p.mass y) ≤ 1 := by
      rw [← p.sum_mass]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun y _ _ => p.mass_nonneg y)
    have hS' : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
    have he : (S.card : ℝ) * stageValue u = (∑ y ∈ S, u (some y)) - 1 := by
      rw [h, subsetValue, mul_comm, div_mul_cancel₀ _ hS'.ne']
    simp only [stageCharge, Option.elim_some, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    linarith

private def labelMasses (q : Law (Option Y)) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun y : Y => q.mass (some y))

omit [Nonempty Y] in
private theorem mem_labelMasses (q : Law (Option Y)) (y : Y) : q.mass (some y) ∈ labelMasses q := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ y)

/-- Largest prior mass of a real label, with the neutral symbol left out. -/
def maxLabelMass (q : Law (Option Y)) : ℝ :=
  (labelMasses q).max' ⟨_, mem_labelMasses q (Classical.choice ‹Nonempty Y›)⟩

theorem mass_le_maxLabelMass (q : Law (Option Y)) (y : Y) :
    q.mass (some y) ≤ maxLabelMass q := Finset.le_max' _ _ (mem_labelMasses q y)

private theorem maxLabelMass_le (q : Law (Option Y)) (c : ℝ)
    (h : ∀ y : Y, q.mass (some y) ≤ c) : maxLabelMass q ≤ c := by
  classical
  unfold maxLabelMass
  apply Finset.max'_le
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  exact h y

/-- Dual objective of the one-step minimax rule. -/
def stageDualScore (u : Option Y → ℝ) (q : Law (Option Y)) : ℝ := q.expect u - maxLabelMass q

theorem expected_stageCharge_le_maxLabelMass (q : Law (Option Y)) (p : Law Y) :
    q.expect (stageCharge p) ≤ maxLabelMass q := by
  have hswap : q.expect (stageCharge p) = p.expect (fun y => q.mass (some y)) := by
    unfold Law.expect
    rw [Fintype.sum_option]
    simp only [stageCharge, Option.elim_none, Option.elim_some, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hswap]
  exact (p.expect_mono (fun y => mass_le_maxLabelMass q y)).trans_eq (p.expect_const _)

theorem stageDualScore_le_stageValue (u : Option Y → ℝ) (q : Law (Option Y)) :
    stageDualScore u q ≤ stageValue u := by
  obtain ⟨p, hp⟩ := stageValue_achieved u
  have hn : q.expect (fun a => u a - stageCharge p a) ≤ stageValue u :=
    (q.expect_mono hp).trans_eq (q.expect_const _)
  have hsplit : q.expect (fun a => u a - stageCharge p a) = q.expect u - q.expect (stageCharge p) := by
    simp [Law.expect, mul_sub, Finset.sum_sub_distrib]
  have hm := expected_stageCharge_le_maxLabelMass q p
  rw [hsplit] at hn
  unfold stageDualScore
  linarith

omit [Nonempty Y] in
/-- The prior uniform on a nonempty set of ordinary labels. -/
def uniformSubsetPrior (S : Finset Y) (hS : S.Nonempty) : Law (Option Y) := by
  classical
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  refine ⟨fun a => a.elim 0 (fun y => if y ∈ S then 1 / (S.card : ℝ) else 0), ?_, ?_⟩
  · intro a
    cases a with
    | none => exact le_rfl
    | some y =>
      change 0 ≤ (if y ∈ S then 1 / (S.card : ℝ) else 0)
      split <;> positivity
  · rw [Fintype.sum_option]
    change (0 : ℝ) + ∑ y : Y, (if y ∈ S then 1 / (S.card : ℝ) else 0) = _
    have hf : (Finset.univ.filter (fun y => y ∈ S)) = S := by ext y; simp
    rw [zero_add, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']

private theorem uniform_maxLabelMass (S : Finset Y) (hS : S.Nonempty) :
    maxLabelMass (uniformSubsetPrior S hS) = 1 / (S.card : ℝ) := by
  classical
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  apply le_antisymm
  · apply maxLabelMass_le
    intro y
    change (if y ∈ S then 1 / (S.card : ℝ) else 0) ≤ _
    split
    · exact le_rfl
    · positivity
  · obtain ⟨y, hy⟩ := hS.exists_mem
    have h := mass_le_maxLabelMass (uniformSubsetPrior S hS) y
    simpa only [uniformSubsetPrior, Option.elim_some, if_pos hy] using h

theorem stageDualScore_uniform (u : Option Y → ℝ) (S : Finset Y) (hS : S.Nonempty) :
    stageDualScore u (uniformSubsetPrior S hS) = subsetValue u S := by
  classical
  rw [stageDualScore, uniform_maxLabelMass, subsetValue, Law.expect, Fintype.sum_option]
  have h (y : Y) : (uniformSubsetPrior S hS).mass (some y) * u (some y) =
      if y ∈ S then (1 / (S.card : ℝ)) * u (some y) else 0 := by
    simp [uniformSubsetPrior, ite_mul]
  simp_rw [uniformSubsetPrior, Option.elim_none, zero_mul, zero_add]
  change (∑ y : Y, ((uniformSubsetPrior S hS).mass (some y) * u (some y))) - _ = _
  simp_rw [h]
  have hf : (Finset.univ.filter (fun y => y ∈ S)) = S := by ext y; simp
  rw [← Finset.sum_filter, hf, ← Finset.mul_sum]
  ring

theorem stageDualScore_neutral (u : Option Y → ℝ) : stageDualScore u (Law.point none) = u none := by
  have h : maxLabelMass (Law.point (none : Option Y)) = 0 := by
    apply le_antisymm
    · apply maxLabelMass_le
      intro y
      simp [Law.point]
    · have h := mass_le_maxLabelMass (Law.point (none : Option Y)) (Classical.choice ‹Nonempty Y›)
      simpa [Law.point] using h
  simp [stageDualScore, h]

/-- The adversary may use only the neutral label or a uniform prior on ordinary labels. -/
theorem stageDualScore_achieved (u : Option Y → ℝ) :
    stageDualScore u (Law.point none) = stageValue u ∨
    ∃ (S : Finset Y) (hS : S.Nonempty), stageDualScore u (uniformSubsetPrior S hS) = stageValue u := by
  obtain h | ⟨S, hS, h⟩ := stageValue_cases u
  · exact Or.inl ((stageDualScore_neutral u).trans h.symm)
  · exact Or.inr ⟨S, hS, (stageDualScore_uniform u S hS).trans h.symm⟩

end LeanPapers.DirectSums.Risk
