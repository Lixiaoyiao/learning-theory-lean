import DT.Layers

/-! The strengthened finite form of the batch recovery lemma. -/
namespace DT.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Network V E) (sp : g.Sparse)

theorem phi_init : g.phi sp 60 ≤ 300 * Fintype.card E := by
  have h0 : g.phi sp 60 ≤ g.phi sp 3600 + g.hard.card * 3540 := by
    unfold phi
    rw [← sum_const_nat (s := g.hard) (f := fun _ => 3540) (fun _ _ => rfl),
      ← sum_add_distrib]
    exact sum_le_sum fun _ _ => by omega
  have h1 := g.contraction sp (t := 60) (by decide)
  change 79 * g.phi sp 3600 ≤ 60 * g.phi sp 60 at h1
  have h2 := card_le_univ g.hard
  have h3 := g.total_size
  omega

theorem phi_anti {a b : ℕ} (hab : a ≤ b) : g.phi sp b ≤ g.phi sp a :=
  sum_le_sum fun _ _ => Nat.sub_le_sub_left hab _

theorem phi_half {t : ℕ} (ht : 60 ≤ t) :
    2 * g.phi sp (2^20*t) ≤ g.phi sp t := by
  have h1 := g.contraction sp ht
  have h2 := g.contraction sp (t := 60*t) (by omega)
  have h3 := g.contraction sp (t := 60*(60*t)) (by omega)
  have h4 := g.phi_anti sp (a := 60*(60*(60*t))) (b := 2^20*t) (by omega)
  omega

theorem phi_iter (k : ℕ) :
    2^k * g.phi sp (60*(2^20)^k) ≤ 300 * Fintype.card E := by
  induction k with
  | zero => simpa using g.phi_init sp
  | succ k ih =>
    have h := g.phi_half sp (t := 60*(2^20)^k)
      (Nat.le_mul_of_pos_right _ (by positivity))
    rw [pow_succ 2 k, pow_succ (2^20) k, ← mul_assoc 60, mul_comm _ (2^20),
      mul_assoc (2^k) 2]
    exact (Nat.mul_le_mul_left _ h).trans ih

/-- Count every use of each left star, including repetitions across requests. -/
theorem read_le (q : Finset E) {t : ℕ} (ht : 60 ≤ t) :
    (∑ e ∈ q, g.cost sp (g.left e)) ≤ q.card * t + 100 * g.phi sp t := by
  let f := fun v => g.cost sp v - t
  have h1 : (∑ e ∈ q, g.cost sp (g.left e)) ≤
      q.card * t + ∑ e ∈ q, f (g.left e) := by
    rw [← sum_const_nat (s := q) (f := fun _ => t) (fun _ _ => rfl), ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    unfold f
    omega
  have heq : g.phi sp t = ∑ v, f v := by
    apply sum_subset (subset_univ _)
    intro v _ h
    exact Nat.sub_eq_zero_of_le ((g.cost_easy sp h).trans ht)
  apply h1.trans
  apply Nat.add_le_add_left
  rw [heq, mul_sum, ← sum_fiberwise q g.left]
  apply sum_le_sum
  intro v _
  have hsub : (q.filter fun e => g.left e = v) ⊆ g.star v := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp he).2⟩
  apply le_trans (b := ∑ _e ∈ q.filter (fun e => g.left e = v), f v)
  · exact sum_le_sum fun e he => le_of_eq (congrArg f (mem_filter.mp he).2)
  · rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul_right _ ((card_le_card hsub).trans (g.star_card _).le)

private theorem dyadic {h m b : ℕ} (hh : 0 < h) (hm : h ≤ m)
    (estimate : ∀ k : ℕ, (2^21)^k*h ≤ m → 2^k*b ≤ 30060*m) :
    b^21 ≤ 60120^21 * m^20 * h := by
  let k := Nat.log (2^21) (m/h)
  have lo : (2^21)^k*h ≤ m := (Nat.le_div_iff_mul_le hh).mp
    (Nat.pow_log_le_self _ (Nat.div_pos hm hh).ne')
  have hi : m ≤ (2^21)^(k+1)*h := (Nat.lt_mul_of_div_lt
    (Nat.lt_pow_succ_log_self (b := 2^21) (by decide) (m/h)) hh).le
  have hpow : (2^21)^k = (2^k)^21 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 21 k]
  apply Nat.le_of_mul_le_mul_left _ (hh.trans_le hm)
  calc
    m * b^21 ≤ ((2^21)^(k+1)*h) * b^21 := Nat.mul_le_mul_right _ hi
    _ = 2^21 * h * (2^k*b)^21 := by rw [pow_succ, hpow, mul_pow]; ring
    _ ≤ 2^21 * h * (30060*m)^21 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (estimate k lo) _)
    _ = m * (60120^21 * m^20 * h) := by ring

theorem batch_bound (q : Finset E) :
    (∑ e ∈ q, g.cost sp (g.left e))^21 ≤
      60120^21 * (Fintype.card E)^20 * q.card := by
  by_cases h : q.Nonempty
  · apply dyadic (card_pos.mpr h) (card_le_univ q)
    intro k hk
    have aux := g.read_le sp q (t := 60*(2^20)^k) (Nat.le_mul_of_pos_right _ (by positivity))
    have hid : 2^k * (q.card * (60*(2^20)^k)) = 60 * ((2^21)^k * q.card) := by
      rw [show (2:ℕ)^21 = 2*2^20 by decide, mul_pow]
      ring
    apply (Nat.mul_le_mul_left _ aux).trans
    rw [mul_add, hid, mul_left_comm (2^k) 100]
    have h2 := g.phi_iter sp k
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Lemma 8. Choose the plans once, before specifying any batch. -/
theorem lemma8 (hs : g.Sparse) :
    ∃ (cost : E → ℕ) (read : E → Finset E),
    (∀ e, g.Plan (g.left e) (cost e) (read e)) ∧
    ∀ q : Finset E, (∑ e ∈ q, cost e)^21 ≤
       60120^21 * Fintype.card E ^ 20 * q.card := by
  choose a ha using g.cost_spec hs
  exact ⟨fun e => g.cost hs (g.left e), fun e => a (g.left e),
    fun e => ha (g.left e), g.batch_bound hs⟩

end DT.Network
