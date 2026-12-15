import Juntas.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Sqrt

/-! The pivotal probability of a fair vote and the retention probability. -/
noncomputable section
open Finset
namespace Juntas

def fairCount (n k : ℕ) : ℝ := (n.choose k : ℝ) / 2^n

def shortGap (r : ℕ) : ℝ := Real.sqrt (1/(2*r:ℝ))

theorem fairCount_middle (n : ℕ) : 1/((n:ℝ)+1) ≤ fairCount n (n/2) := by
  have h : 2^n ≤ (n+1) * n.choose (n/2) := by
    calc
      2^n = ∑ k ∈ range (n+1), n.choose k := (Nat.sum_range_choose n).symm
      _ ≤ ∑ _k ∈ range (n+1), n.choose (n/2) := sum_le_sum fun k _ => Nat.choose_le_middle k n
      _ = _ := by simp
  unfold fairCount
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast h

theorem central_square (j : ℕ) (hj : 1 ≤ j) :
    (16 : ℝ)^j ≤ 4 * j * (j.centralBinom : ℝ)^2 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [Nat.centralBinom,Nat.choose]
  | succ j _ ih =>
    have h : ((j:ℝ)+1) * (Nat.centralBinom (j+1) : ℝ) =
        2 * (2*j+1) * (j.centralBinom : ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
    push_cast
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < j+1 by positivity)).mp
    rw [pow_succ]
    calc
      _ ≤ (j+1 : ℝ) * (4 * j * (j.centralBinom : ℝ)^2 * 16) := by gcongr
      _ ≤ 4 * (2 * (2*(j:ℝ)+1) * (j.centralBinom : ℝ))^2 := by
        linarith only [sq_nonneg (j.centralBinom : ℝ)]
      _ = _ := by rw [← h]; ring

theorem shortGap_pos {r : ℕ} (hr : 0 < r) : 0 < shortGap r := by
  unfold shortGap
  positivity

theorem fairCount_tie {r j : ℕ} (h : 2*j+1 ≤ r) :
    shortGap r ≤ fairCount (2*j) j := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [shortGap,Real.sqrt_le_iff]
  constructor
  · unfold fairCount; positivity
  rw [fairCount,div_pow,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [show 2*j*2 = 4*j by ring,pow_mul,show (2:ℝ)^4 = 16 by norm_num]
  by_cases hj : j = 0
  · subst j
    have hh : (1:ℝ) ≤ r := by exact_mod_cast h
    norm_num
    linarith
  have h' : (4:ℝ)*j ≤ 2*r := by exact_mod_cast (show 4*j ≤ 2*r by omega)
  exact (central_square j (by omega)).trans (by
    rw [Nat.centralBinom_eq_two_mul_choose,mul_comm _ (2*(r:ℝ))]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _))

end Juntas
