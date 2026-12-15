import Juntas.SparseColumns

/-! Bounds without logarithms for a ratio of binomial coefficients. -/
noncomputable section
namespace Juntas.Decoding
variable {u n s : ℕ}

theorem ratio_cross (h : u ≤ n) (s : ℕ) :
    u.descFactorial s * n^s ≤ n.descFactorial s * u^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hn : (u-s)*n ≤ (n-s)*u := by
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm n u]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ',pow_succ',
      mul_mul_mul_comm (u-s),mul_mul_mul_comm (n-s)]
    exact Nat.mul_le_mul hn ih

theorem upper_ratio (h : u ≤ n) (hs : s ≤ n) (hn : 0 < n) :
    (u.choose s:ℝ) / n.choose s ≤ ((u:ℝ)/n)^s := by
  have hc := Nat.choose_pos hs
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (n.choose s:ℝ)]
  have hp := ratio_cross h s
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc,mul_assoc] at hp
  exact_mod_cast Nat.le_of_mul_le_mul_left hp (Nat.factorial_pos _)

theorem lower_ratio (hs : s ≤ n) (hn : 0 < n) :
    (((u+1-s:ℕ):ℝ)/n)^s ≤ (u.choose s:ℝ)/n.choose s := by
  have hc := Nat.choose_pos hs
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (n.choose s:ℝ)]
  have hp := Nat.mul_le_mul (Nat.descFactorial_le_pow n s) (Nat.pow_sub_le_descFactorial u s)
  rw [mul_comm (n^s),Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc,mul_assoc] at hp
  exact_mod_cast Nat.le_of_mul_le_mul_left hp (Nat.factorial_pos _)

end Juntas.Decoding
