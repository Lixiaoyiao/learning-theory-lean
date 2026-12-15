import Juntas.RunningTime
import Mathlib.Data.Nat.Log

/-! Squaring the input and taking the integer binary logarithm both
preserve divergence. These lemmas are used for the polynomial and
parameterized consequences. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas

theorem squares_tend : Tendsto (fun n : ℕ => n^2) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide : 2 ≠ 0) n) tendsto_id

theorem log2_tends : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (2^k)).mono (fun _ h => Nat.le_log_of_pow_le (by decide) h)

theorem integer_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    Nat.log 2 n * log 2 ≤ log n ∧ log n ≤ 2*Nat.log 2 n := by
  have hp : 0 < n := by omega
  have h₁ : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have h₂ : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have he := log_le_log (by positivity : (0:ℝ) < n) h₂
  rw [log_pow,Nat.cast_add,Nat.cast_one] at he
  have hr : (1:ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn : 2^1 ≤ n)
  have hh : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := log_le_log (by positivity) h₁
  rw [log_pow] at hl
  exact ⟨hl,by nlinarith⟩

theorem min_grows {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun i => min (a i) (b i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [ha.eventually (eventually_ge_atTop j),hb.eventually
    (eventually_ge_atTop j)] with i hi hj
  exact le_min hi hj

theorem log_sq_little {Q : ℕ → ℕ}
    (h : Little (fun n => (Q n:ℝ)) (fun n => log (n:ℝ)^2)) :
    Little (fun n => (Q (n^2):ℝ)) (fun n => Nat.log 2 (n^2)*log ((n^2:ℕ):ℝ)) := by
  have hh : Little (fun n => (Q (n^2):ℝ)) (fun n => log ((n^2:ℕ):ℝ)^2) :=
    fun ε he => squares_tend.eventually (h ε he)
  refine hh.rescale (by norm_num : (0:ℝ)<2) ?_
  filter_upwards [squares_tend.eventually (eventually_ge_atTop 2)] with n hn
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (integer_log_bounds hn).2
    (log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn)))

end Juntas
