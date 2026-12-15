import Juntas.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! A mode estimate for a binomial random variable with integral mean.
It replaces the use of Stirling by a finite factor of n+1. -/
noncomputable section
open Finset
namespace Juntas.Decoding
variable {n i w : ℕ} {p : ℝ}

def binMass (n : ℕ) (p : ℝ) (i : ℕ) := (n.choose i:ℝ) * p^i * (1-p)^(n-i)

theorem binMass_pos (hp : 0 ≤ p) (h : p ≤ 1) (n i : ℕ) : 0 ≤ binMass n p i := by
  have : 0 ≤ 1-p := sub_nonneg.mpr h
  unfold binMass
  positivity

theorem binMass_sum (n : ℕ) (p : ℝ) : ∑ i ∈ range (n+1), binMass n p i = 1 := by
  calc
    _ = (p+(1-p))^n := by
      rw [add_pow]
      apply sum_congr rfl
      intro i _
      unfold binMass
      ring
    _ = 1 := by simp

theorem binMass_step (hi : i < n) (p : ℝ) :
    binMass n p i * ((n-i:ℝ)*p) = binMass n p (i+1) * ((i+1:ℝ)*(1-p)) := by
  have he : (n.choose (i+1):ℝ) * (i+1:ℝ) = (n.choose i:ℝ) * (n-i:ℝ) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub hi.le] at hh
    exact hh
  unfold binMass
  rw [show n-i=n-(i+1)+1 by omega,pow_succ,pow_succ]
  linear_combination -(p^i * p * (1-p)^(n-(i+1)) * (1-p)) * he

theorem binMass_mode (hp : 0 < p) (h : p < 1) (hw : w ≤ n)
    (hm : n*p = (w:ℝ)) (hi : i ≤ n) :
    binMass n p i ≤ binMass n p w := by
  have hn := binMass_pos hp.le h.le n
  have hleft (j : ℕ) (hw' : j ≤ w) (hi' : i ≤ j) : binMass n p i ≤ binMass n p j := by
    induction j,hi' using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hj' : (j:ℝ)+1 ≤ n*p := by rw [hm]; exact_mod_cast hw'
      have hle : (j+1:ℝ)*(1-p) ≤ ((n:ℝ)-j)*p := by linarith
      have he := binMass_step (show j < n by omega) p
      have h₀ : 0 < (j+1:ℝ)*(1-p) := by have := sub_pos.mpr h; positivity
      have hh : binMass n p j ≤ binMass n p (j+1) :=
        le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hle (hn j)).trans_eq he) h₀
      exact (ih (by omega)).trans hh
  rcases le_total i w with hl|hl
  · exact hleft w le_rfl hl
  clear hleft
  induction i,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hj' : n*p ≤ (j:ℝ) := by rw [hm]; exact_mod_cast hj
    have hle : ((n:ℝ)-j)*p ≤ (j+1:ℝ)*(1-p) := by linarith
    have he := binMass_step (show j < n by omega) p
    have h₀ : 0 < (j+1:ℝ)*(1-p) := by have := sub_pos.mpr h; positivity
    exact (le_of_mul_le_mul_right (he.symm.trans_le
      (mul_le_mul_of_nonneg_left hle (hn j))) h₀).trans (ih (by omega))

end Juntas.Decoding
