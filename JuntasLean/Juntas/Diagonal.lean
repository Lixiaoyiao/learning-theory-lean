import Juntas.Growth
import Mathlib.Data.Nat.Log

/-! The growing computable prefix argument (Corollary 11).
time i is the finite clock at which the computation of F i halts.
Only the remaining shared budget can be charged to the next attempt. -/
open Filter
namespace Juntas.Parameter
variable (F time : ℕ → ℕ)

def scan (limit : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r+1, i, budget =>
      if time i ≤ budget ∧ F i ≤ limit then
        1 + scan limit r (i+1) (budget-time i)
      else 0

def spent : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, i => time i + spent r (i+1)

def height : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, i => max (F i) (height r (i+1))

theorem completed (limit r i budget : ℕ) :
    let j := scan F time limit r i budget
    j ≤ r ∧ spent time j i ≤ budget ∧ height F j i ≤ limit := by
  induction r generalizing i budget with
  | zero => simp [scan,spent,height]
  | succ r ih =>
    rw [scan]
    split
    · rename_i h
      specialize ih (i+1) (budget-time i)
      dsimp only at *
      rw [Nat.add_comm 1,spent,height]
      omega
    simp [spent,height]

theorem enough (j r i budget limit : ℕ) (hr : j ≤ r) (ht : spent time j i ≤ budget)
    (hf : height F j i ≤ limit) : j ≤ scan F time limit r i budget := by
  induction j generalizing r i budget with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [spent] at ht
      rw [height] at hf
      rw [scan,if_pos (by omega)]
      have := ih r (i+1) (budget-time i) (by omega) (by omega) (by omega)
      omega

theorem height_last (j i : ℕ) (hj : 0 < j) :
    F (i+j-1) ≤ height F j i := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [height]
    cases j with
    | zero => simp
    | succ j =>
      have he := ih (i+1) (by omega)
      rw [show i+(j+1+1)-1=(i+1)+(j+1)-1 by omega]
      exact he.trans (le_max_right _ _)

def size (n : ℕ) := max 1 (scan F time n (Nat.log 2 n) 1 n)

theorem eventually_complete (j : ℕ) :
    ∀ᶠ n in atTop, j ≤ scan F time n (Nat.log 2 n) 1 n := by
  filter_upwards [eventually_ge_atTop (2^j),eventually_ge_atTop (spent time j 1),
    eventually_ge_atTop (height F j 1)] with n hn ht hf
  exact enough F time j _ _ _ _ (Nat.le_log_of_pow_le (by decide) hn) ht hf

theorem size_grows : Tendsto (size F time) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_complete F time b).mono (fun _ h => h.trans (le_max_right _ _))

theorem size_feasible :
    ∀ᶠ n in atTop, 1 ≤ size F time n ∧ size F time n ≤ Nat.log 2 n ∧
      F (size F time n) ≤ n ∧ spent time (size F time n) 1 ≤ n := by
  filter_upwards [eventually_complete F time 1] with n hn
  rw [size,max_eq_right hn]
  obtain ⟨hr,ht,hf⟩ := completed F time n (Nat.log 2 n) 1 n
  refine ⟨hn,hr,?_,ht⟩
  simpa [Nat.add_comm] using (height_last F _ 1 hn).trans hf

theorem fpt_polynomial (c : ℕ) :
    ∀ᶠ n in atTop, F (size F time n)*n^c ≤ n^(c+1) := by
  filter_upwards [size_feasible F time] with n hn
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hn.2.2.1

end Juntas.Parameter
