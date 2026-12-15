import Juntas.Corollaries

/-! The sublinear-product consequence, and the substitution n=N².
The source sparsity is chosen on the substituted instance sizes. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Trade

def timeScale (r : ℕ → ℕ) (s : ℕ → ℝ) (n : ℕ) :=
  expense (r n) (s n) * log (n:ℝ)

variable {P : ∀ n, PAC.Concept n} {r M T Q : ℕ → ℕ} {u s : ℕ → ℝ}

theorem product_clock
    (hs : ∀ᶠ n in atTop, 1 ≤ s n)
    (hu : Little (fun n => u n*s n) (fun n => r n))
    (ht : ∀ᶠ n in atTop, (T n:ℝ) ≤ (n:ℝ)^u n) :
    Fast (timeScale r s) T := by
  intro ε he
  filter_upwards [eventually_ge_atTop 1,hs,hu ε he,ht] with n hn h₁ h₂ h₃
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : u n ≤ ε * (r n/s n) := by
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
    exact h₂
  refine h₃.trans ?_
  rw [rpow_def_of_pos hp,timeScale,exp_le_exp,← mul_assoc,mul_comm (log _)]
  exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
    (le_max_right _ _) he.le)) (log_nonneg (by exact_mod_cast hn))

theorem grows_along (hr : Tendsto r atTop atTop)
    (hu : ∀ᶠ n in atTop, r n ≤ Nat.log 2 n) (hs : ∀ᶠ n in atTop, 1 ≤ s n) :
    Sequence (along r) (fun N => s (N^2)) := by
  refine ⟨hr.comp squares_tend,?_,squares_tend.eventually hs⟩
  filter_upwards [squares_tend.eventually hu,squares_tend.eventually (eventually_ge_atTop 1)]
    with N hh hn
  exact (Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_log_le_self 2 (by omega))

theorem product_lower
    (hr : Tendsto r atTop atTop) (hr' : ∀ᶠ n in atTop, r n ≤ Nat.log 2 n)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n)
    (hu : Little (fun n => u n*s n) (fun n => r n))
    (ht : ∀ᶠ n in atTop, (T n:ℝ) ≤ (n:ℝ)^u n)
    (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hc : ∀ᶠ n in atTop, (M n:ℝ) ≤ (n:ℝ)^s n)
    (hp : ∀ᶠ n in atTop, PAC.disjoint n (r n) ≤ P n)
    (hl : ∀ᶠ n in atTop, PAC.Passive (P n) (M n)) :
    Consequence (along r) (fun N => s (N^2)) (along M) (fun _ => 0) (along T)
      (fun N => (M (N^2)+400)*blocks (r (N^2)) (s (N^2))) :=
  passive_4 (P := fun N => P (N^2)) (grows_along hr hr' hs)
    ((product_clock hs hu ht).comp squares_tend) (squares_tend.eventually hm)
    (squares_tend.eventually hc) (squares_tend.eventually hp) (squares_tend.eventually hl)

theorem hybrid_general
    (hr : Tendsto r atTop atTop) (hr' : ∀ᶠ n in atTop, r n ≤ Nat.log 2 n)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (ht : Fast (timeScale r s) T)
    (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hc : ∀ᶠ n in atTop, (M n:ℝ) ≤ (n:ℝ)^s n)
    (hq : Little (fun n => (Q n:ℝ)) (timeScale r s))
    (hp : ∀ᶠ n in atTop, PAC.disjoint n (r n) ≤ P n)
    (hl : ∀ᶠ n in atTop, PAC.Hybrid (P n) (M n) (Q n)) :
    Consequence (along r) (fun N => s (N^2)) (along M) (along Q) (along T)
      (rows (along r) (fun N => s (N^2)) (along M) (along Q)) :=
  hybrid_7 (P := fun N => P (N^2)) (grows_along hr hr' hs)
    (ht.comp squares_tend) (squares_tend.eventually hm) (squares_tend.eventually hc)
    (fun ε he => squares_tend.eventually (hq ε he)) (squares_tend.eventually hp)
    (squares_tend.eventually hl)

end Juntas.Trade
