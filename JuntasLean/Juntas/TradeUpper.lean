import Juntas.TradeCut
import Juntas.Cap

/-! Use the real sample exponent, not an integer relaxation, in
Theorems 4 and 10. The sum of the two enumeration degrees is bounded
by three times the claimed exponent. -/
noncomputable section
open Real Finset
namespace Juntas.Trade
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Family ι} {r : ℕ} {s : ℝ}

theorem upper_4 (h : Valid F) (ho : F.card % 2 = 1)
    (hr : (positions F).card ≤ r) (hr₀ : 1 ≤ r) (hs : 1 ≤ s)
    (hrL : r ≤ Nat.log 2 (Fintype.card ι)) (hn : 2^128 ≤ Fintype.card ι) :
    let L := Nat.log 2 (Fintype.card ι)
    let a := cutoff r s
    (((r/a+a:ℕ):ℝ) ≤ 3*expense r s) ∧
    ((firstCount L + secondCount L (Fintype.card ι) a : ℕ) : ℝ) ≤
      (Fintype.card ι:ℝ)^s ∧
    2/3 ≤ mass (fun z : (Fin (firstCount L) → Cube ι) ×
        (Fin (secondCount L (Fintype.card ι) a) → Cube ι) =>
      learnBlocks r a z.1 (threshold F ∘ z.1) z.2 (threshold F ∘ z.2) = F) := by
  obtain ⟨ha,hb,hc,hd⟩ := cutoff_bounds hr₀ hs
  have hp : Fintype.card ι ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  refine ⟨by simpa only [Nat.cast_add] using hd,?_⟩
  exact upper_ten h ho hr hrL ha hb hc (Nat.le_log_of_pow_le (by decide) hn)
    (Nat.pow_log_le_self _ hp) (Nat.lt_pow_succ_log_self (by decide) _).le

theorem table_bound (n d : ℕ) (hn : 1 ≤ n) (hd : d+1 ≤ n) : dimPoly n d ≤ n^(d+1) := by
  rw [pow_succ']
  exact (dim_le d hn).trans (Nat.mul_le_mul_right _ hd)

end Juntas.Trade
