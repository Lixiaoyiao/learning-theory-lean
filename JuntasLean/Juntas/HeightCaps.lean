import Juntas.QueryScale

/-! Elementary dimension and size estimates. -/
noncomputable section
open Real
namespace Juntas.Decoding
variable {u k : ℕ}

theorem dimension_pos (u : ℕ) : 0 < dimension u := by unfold dimension; positivity
theorem population_pos (u : ℕ) : 0 < population u := by unfold population; positivity
theorem height_pos (u k : ℕ) : 0 < height u k :=
  lt_of_lt_of_le (dimension_pos u) (Nat.le_add_right _ _)

theorem dimension_log (u : ℕ) : log (dimension u) = (3/4)*sizeLog u := by
  rw [sizeLog_eq,dimension,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  push_cast
  ring

theorem fraction (u : ℕ) : (dimension u:ℝ)/population u = exp (-(sizeLog u/4)) := by
  have hp := population_pos u
  have hd := dimension_pos u
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (exp_pos _))
  rw [log_div (by positivity)
    (by positivity),dimension_log,log_exp]
  unfold sizeLog
  ring

theorem dimension_cubic (hu : 4 ≤ u) : 4096*u^3 ≤ dimension u := by
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show u ≤ 2^u from (Nat.lt_two_pow_self).le) 3))
  change 2^12 * (2^u)^3 ≤ 2^(6*u)
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dimension_covers (hu : 4 ≤ u) (hk : k ≤ 8*u) :
    512*k ≤ dimension u := by
  have hh := Nat.le_self_pow (by decide : 3 ≠ 0) u
  have he := dimension_cubic hu
  omega

theorem height_bounds (hu : 4 ≤ u) (hk : k ≤ 8*u) :
    height u k ≤ 2*dimension u ∧ 2*dimension u ≤ population u := by
  constructor
  · unfold height
    have := dimension_covers hu hk
    omega
  rw [dimension,population,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem choose_population (hu : 2 ≤ u) (h1 : 1 ≤ k) (hk : k ≤ 8*u) :
    population u ≤ (population u).choose k := by
  have he : 2*k ≤ population u := by
    have hs : 16*u ≤ population u := by
      apply le_trans (Nat.mul_le_mul_left _ (show u ≤ 2^u from (Nat.lt_two_pow_self).le))
      change 2^4*2^u ≤ 2^(8*u)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  clear hk
  induction k,h1 using Nat.le_induction with
  | base => simp
  | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

end Juntas.Decoding
