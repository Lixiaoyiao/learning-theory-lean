import Juntas.EightEleven

/-! Other quantifier forms of the binary result. A purported small
running time also caps the sample count, even without a separate
sample cap in the second part. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Trade

variable {r T M Q : ℕ → ℕ} {s u : ℕ → ℝ} {C : SparseModel}
    {P : ∀ n, PAC.Concept n} {a : ℕ}

theorem product_impossible (A : ∀ n, PassiveMachine n (M n))
    (V : PassiveRun C (along r) (fun N => s (N^2)) (along T)
      (M := along M) (fun N => A (N^2)))
    (hS : S C (sparse (along r) (fun N => s (N^2))))
    (hr : Tendsto r atTop atTop) (hr' : ∀ᶠ n in atTop, r n ≤ Nat.log 2 n)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n)
    (hu : Little (fun n => u n*s n) (fun n => r n))
    (ht : ∀ᶠ n in atTop, (T n:ℝ) ≤ (n:ℝ)^u n)
    (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hc : ∀ᶠ n in atTop, (M n:ℝ) ≤ (n:ℝ)^s n)
    (hp : ∀ᶠ n in atTop, PAC.disjoint n (r n) ≤ P n) :
    ¬ (∀ᶠ n in atTop, passiveGood (A n) (P n)) :=
  fun hl => lower_4 (P := fun N => P (N^2)) V (grows_along hr hr' hs) hS
    ((product_clock hs hu ht).comp squares_tend) (squares_tend.eventually hm)
    (squares_tend.eventually hc) (squares_tend.eventually hp) (squares_tend.eventually hl)

def uncapped (r : ℕ → ℕ) (N : ℕ) := √(r (N^2):ℝ)

theorem unrestricted_4 (A : ∀ n, PassiveMachine n (M n))
    (V : PassiveRun C (along r) (uncapped r) (along T)
      (M := along M) (fun N => A (N^2)))
    (hS : S C (sparse (along r) (uncapped r)))
    (hr : Tendsto r atTop atTop) (hr' : ∀ᶠ n in atTop, r n ≤ Nat.log 2 n)
    (ht : Fast (fun n => √(r n:ℝ) * log (n:ℝ)) T)
    (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hp : ∀ᶠ n in atTop, PAC.disjoint n (r n) ≤ P n) :
    ¬ (∀ᶠ n in atTop, passiveGood (A n) (P n)) := by
  intro hl
  let s := fun n => √(r n:ℝ)
  have he : ∀ᶠ n in atTop, 1 ≤ s n :=
    (hr.eventually (eventually_ge_atTop 1)).mono
      (fun n hn => Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have hs := grows_along hr hr' he
  have hf : Fast (timeScale r s) T := by
    refine ht.rescale (by norm_num : (0:ℝ)<1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (log_nonneg (by exact_mod_cast hn))
  have hc : ∀ᶠ n in atTop, (M n:ℝ) ≤ (n:ℝ)^s n := by
    filter_upwards [ht 1 (by norm_num),hm,eventually_ge_atTop 1] with n hT hM hn
    rw [rpow_def_of_pos (by positivity)]
    refine le_trans (by exact_mod_cast hM : (M n:ℝ) ≤ T n) (hT.trans_eq ?_)
    rw [one_mul,mul_comm]
  exact lower_4 (P := fun N => P (N^2)) V hs hS (hf.comp squares_tend)
    (squares_tend.eventually hm) (squares_tend.eventually hc)
    (squares_tend.eventually hp) (squares_tend.eventually hl)

theorem query_impossible (A : ∀ n, QueryMachine n (M n) (Q n))
    (V : QueryRun C (along r) (fun N => s (N^2)) (along T)
      (M := along M) (Q := along Q) (fun N => A (N^2)))
    (hS : S C (sparse (along r) (fun N => s (N^2))))
    (hr : Tendsto r atTop atTop) (hr' : ∀ᶠ n in atTop, r n ≤ Nat.log 2 n)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (ht : Fast (timeScale r s) T)
    (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hc : ∀ᶠ n in atTop, (M n:ℝ) ≤ (n:ℝ)^s n)
    (hq : Little (fun n => (Q n:ℝ)) (timeScale r s))
    (hp : ∀ᶠ n in atTop, PAC.disjoint n (r n) ≤ P n) :
    ¬ (∀ᶠ n in atTop, (A n).good (P n)) :=
  fun hl => lower_7 (P := fun N => P (N^2)) V (grows_along hr hr' hs) hS
    (ht.comp squares_tend) (squares_tend.eventually hm) (squares_tend.eventually hc)
    (fun ε he => squares_tend.eventually (hq ε he)) (squares_tend.eventually hp)
    (squares_tend.eventually hl)

end Juntas.Trade
