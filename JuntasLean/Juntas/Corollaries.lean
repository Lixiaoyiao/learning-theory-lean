import Juntas.PolyTransfer
import Juntas.Diagonal

/-! Tree and DNF containment, the hybrid penalty at logarithmic
relevance, and diagonalization of the arbitrary parameter factor. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Trade
variable {M T Q L r : ℕ → ℕ} {a : ℕ} {P : ∀ n, PAC.Concept n}

def Structures (P : ∀ n, PAC.Concept n) (L : ℕ → ℕ) :=
  (∀ n, P n = PAC.trees n (L n)) ∨ (∀ n, P n = PAC.formulas n (L n))

theorem Structures.contains (hp : Structures P L) {n R : ℕ} (hr : 2^R ≤ L n) :
    PAC.disjoint n R ≤ P n := by
  refine PAC.equal_junta.trans ?_
  cases hp with
  | inl h => rw [h]; exact PAC.junta_tree hr
  | inr h => rw [h]; exact PAC.junta_formula hr

theorem size_dichotomy (hL : Tendsto L atTop atTop) (hp : Structures P L)
    (ha : 1 ≤ a) (ht : ∀ᶠ n in atTop, T n ≤ n^a) (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hl : ∀ᶠ n in atTop, PAC.Passive (P n) (M n)) :
    PolynomialConsequence (fun n => Nat.log 2 (L n)) M T a := by
  refine polynomial_transfer (log2_tends.comp hL) ha ht hm ?_ hl
  filter_upwards [hL.eventually (eventually_ge_atTop 1)] with n hn
  exact hp.contains ((Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
    (Nat.pow_log_le_self 2 (by omega)))

def logarithmic (N : ℕ) := Nat.log 2 (N^2)
theorem log_sequence (ha : 1 ≤ a) : Sequence logarithmic (constantScale a) := by
  refine ⟨log2_tends.comp squares_tend,?_,Eventually.of_forall (fun _ => ?_)⟩
  · exact (squares_tend.eventually (eventually_ge_atTop 1)).mono fun _ hn =>
      Nat.pow_log_le_self _ (by omega)
  unfold constantScale
  exact_mod_cast ha

theorem corollary_8 (hp : Structures P (fun n => n)) (ha : 1 ≤ a)
    (ht : ∀ᶠ n in atTop, T n ≤ n^a) (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hq : Little (fun n => (Q n:ℝ)) (fun n => log (n:ℝ)^2))
    (hl : ∀ᶠ n in atTop, PAC.Hybrid (P n) (M n) (Q n)) :
    Consequence logarithmic (constantScale a) (along M) (along Q) (along T)
      (rows logarithmic (constantScale a) (along M) (along Q)) := by
  have hs := log_sequence ha
  refine hybrid_7 (P := fun N => P (N^2)) hs (poly_time hs ⟨a,ht⟩)
    (squares_tend.eventually hm) (poly_cap ((hm.and ht).mono fun _ h => h.1.trans h.2))
    (mq_cost (Eventually.of_forall fun _ => rfl) ha (log_sq_little hq)) ?_
    (squares_tend.eventually hl)
  filter_upwards [squares_tend.eventually (eventually_ge_atTop 1)] with N hn
  exact hp.contains (Nat.pow_log_le_self 2 (by omega))

theorem hybrid_polynomial (hr : Tendsto r atTop atTop)
    (hu : ∀ᶠ n in atTop, 2^r n ≤ n) (ha : 1 ≤ a) (ht : ∀ᶠ n in atTop, T n ≤ n^a)
    (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hq : Little (fun n => (Q n:ℝ)) (fun n => r n*log (n:ℝ)))
    (hl : ∀ᶠ n in atTop, PAC.Hybrid (PAC.disjoint n (r n)) (M n) (Q n)) :
    Consequence (along r) (constantScale a) (along M) (along Q) (along T)
      (rows (along r) (constantScale a) (along M) (along Q)) := by
  have hs : Sequence (along r) (constantScale a) :=
    ⟨hr.comp squares_tend,squares_tend.eventually hu,Eventually.of_forall
      (fun _ => by unfold constantScale; exact_mod_cast ha)⟩
  refine hybrid_7 (P := fun N => PAC.disjoint (N^2) (along r N)) hs (poly_time hs ⟨a,ht⟩)
    (squares_tend.eventually hm) (poly_cap ((hm.and ht).mono fun _ h => h.1.trans h.2))
    (mq_cost (Eventually.of_forall fun _ => rfl) ha ?_) (Eventually.of_forall (fun _ => le_rfl))
    (squares_tend.eventually hl)
  exact fun ε hε => squares_tend.eventually (hq ε hε)

theorem diagonal_11 (F time : ℕ → ℕ) (c : ℕ) (M : ℕ → ℕ → ℕ)
    (hm : ∀ n r, M n r ≤ F r*n^c)
    (hl : ∀ n r, 1 ≤ r → r ≤ Nat.log 2 n → PAC.Passive (PAC.junta n r) (M n r)) :
    PolynomialConsequence (Parameter.size F time)
      (fun n => M n (Parameter.size F time n))
      (fun n => F (Parameter.size F time n)*n^c) (c+1) := by
  let R := Parameter.size F time
  refine polynomial_transfer (P := fun n => PAC.junta n (R n))
    (Parameter.size_grows _ _) (by omega) (Parameter.fpt_polynomial _ _ _)
    (Eventually.of_forall (fun n => hm n (R n))) ?_ ?_
  · filter_upwards [Parameter.size_feasible F time] with n hn
    rw [min_eq_left hn.2.1]
    exact PAC.equal_junta
  exact (Parameter.size_feasible F time).mono fun n hn => hl n _ hn.1 hn.2.1

end Juntas.Trade
