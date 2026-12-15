import Juntas.AssumptionS
import Juntas.Corollaries
import Juntas.ProductTrade

/-! The square subsequence is sufficient to contradict success on
all large n. In the passive fixed-exponent applications the weaker,
polynomial-time version of S alone is used. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Trade
variable {r T M Q L : ℕ → ℕ} {C : SparseModel} {a : ℕ} {P : ∀ n, PAC.Concept n}

theorem structures_8 (B : ∀ n, QueryMachine n (M n) (Q n))
    (V : QueryRun C logarithmic (constantScale a) (along T)
      (M := along M) (Q := along Q) (fun N => B (N^2)))
    (hS : S C (sparse logarithmic (constantScale a)))
    (hp : Structures P (fun n => n)) (ha : 1 ≤ a)
    (ht : ∀ᶠ n in atTop, T n ≤ n^a) (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hq : Little (fun n => (Q n:ℝ)) (fun n => log (n:ℝ)^2)) :
    ¬ (∀ᶠ n in atTop, (B n).good (P n)) := by
  intro hb
  have hs := log_sequence ha
  refine lower_7 (P := fun N => P (N^2)) V hs hS (poly_time hs ⟨a,ht⟩)
    (squares_tend.eventually hm) (poly_cap ((hm.and ht).mono fun _ h => h.1.trans h.2))
    (mq_cost (Eventually.of_forall fun _ => rfl) ha (log_sq_little hq)) ?_
    (squares_tend.eventually hb)
  filter_upwards [squares_tend.eventually (eventually_ge_atTop 1)] with N hn
  exact hp.contains (Nat.pow_log_le_self 2 (by omega))

theorem polynomial_lower (A : ∀ n, PassiveMachine n (M n))
    (V : PassiveRun C (restrictedSize r) (constantScale a) (along T)
      (M := along M) (fun N => A (N^2)))
    (hS : PolyS C (sparse (restrictedSize r) (constantScale a)))
    (hr : Tendsto r atTop atTop) (ha : 1 ≤ a)
    (ht : ∀ᶠ n in atTop, T n ≤ n^a) (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hp : ∀ᶠ n in atTop, PAC.disjoint n (min (r n) (Nat.log 2 n)) ≤ P n) :
    ¬ (∀ᶠ n in atTop, passiveGood (A n) (P n)) := by
  intro hl
  have h := slow_sequence hr ha
  have hT : Poly T := ⟨a,ht⟩
  have hc := poly_cap (M := M) (a := a) ((hm.and ht).mono fun _ h => h.1.trans h.2)
  obtain ⟨p,B,hb,hu⟩ := V.cost
  apply hS h.weight_grows h.sparse_legal V.F B hb ((polynomial_cost h (hT.mono hm) hT p).mono hu)
  exact V.advantage (P := fun N => P (N^2)) h (poly_time h (hT.mono hm)) hc
    (squares_tend.eventually hp) (squares_tend.eventually hl)

theorem unbounded_size (A : ∀ n, PassiveMachine n (M n))
    (V : PassiveRun C (restrictedSize (fun n => Nat.log 2 (L n))) (constantScale a) (along T)
      (M := along M) (fun N => A (N^2)))
    (hS : PolyS C (sparse (restrictedSize (fun n => Nat.log 2 (L n))) (constantScale a)))
    (hL : Tendsto L atTop atTop) (hp : Structures P L)
    (ha : 1 ≤ a) (ht : ∀ᶠ n in atTop, T n ≤ n^a) (hm : ∀ᶠ n in atTop, M n ≤ T n) :
    ¬ (∀ᶠ n in atTop, passiveGood (A n) (P n)) := by
  refine polynomial_lower A V hS (log2_tends.comp hL) ha ht hm ?_
  filter_upwards [hL.eventually (eventually_ge_atTop 1)] with n hn
  exact hp.contains ((Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
    (Nat.pow_log_le_self 2 (by omega)))

theorem no_fpt_11 (F time : ℕ → ℕ) (c : ℕ)
    (m : ℕ → ℕ → ℕ) (A : ∀ n r, PassiveMachine n (m n r))
    (hm : ∀ n r, m n r ≤ F r*n^c)
    (V : PassiveRun C (restrictedSize (Parameter.size F time)) (constantScale (c+1))
      (along (fun n => F (Parameter.size F time n)*n^c))
      (M := along (fun n => m n (Parameter.size F time n)))
      (fun N => A (N^2) (Parameter.size F time (N^2))))
    (hS : PolyS C (sparse (restrictedSize (Parameter.size F time)) (constantScale (c+1)))) :
    ¬ (∀ n r, 1 ≤ r → r ≤ Nat.log 2 n → passiveGood (A n r) (PAC.junta n r)) := by
  intro hl
  let R := Parameter.size F time
  refine polynomial_lower (P := fun n => PAC.junta n (R n))
    (M := fun n => m n (R n)) (T := fun n => F (R n)*n^c) (fun n => A n (R n))
    V hS (Parameter.size_grows _ _) (by omega) (Parameter.fpt_polynomial _ _ _)
    (Eventually.of_forall (fun n => hm n (R n))) ?_ ?_
  · filter_upwards [Parameter.size_feasible F time] with n hn
    rw [min_eq_left hn.2.1]
    exact PAC.equal_junta
  exact (Parameter.size_feasible F time).mono fun n hn => hl n _ hn.1 hn.2.1

end Juntas.Trade
