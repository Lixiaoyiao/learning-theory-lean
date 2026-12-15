import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bit bounds by explicit unreduced fractions. Both integers may
be signed. One extra sign bit per integer suffices. -/
open Finset
namespace Juntas.Numeric

def Sized (b : ℕ) (x : ℚ) :=
  ∃ n d : ℤ, d ≠ 0 ∧ x = (n:ℚ)/d ∧ n.natAbs ≤ 2^b ∧ d.natAbs ≤ 2^b

namespace Sized
variable {x y : ℚ} {b c : ℕ}

theorem mono (h : Sized b x) (hc : b ≤ c) : Sized c x := by
  obtain ⟨n,d,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨n,d,h₁,h₂,h₃.trans (Nat.pow_le_pow_right (by decide) hc),
    h₄.trans (Nat.pow_le_pow_right (by decide) hc)⟩

theorem integer {z : ℤ} (h : z.natAbs ≤ 2^b) : Sized b (z:ℚ) :=
  ⟨z,1,one_ne_zero,by simp,h,by simpa using one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := b)⟩

theorem nat {n : ℕ} (h : n ≤ 2^b) : Sized b (n:ℚ) := by
  simpa using integer (z := (n:ℤ)) h

theorem number (n : ℕ) : Sized n (n:ℚ) := nat (Nat.lt_two_pow_self.le)

theorem zero (b : ℕ) : Sized b 0 := by simpa using nat (b := b) (Nat.zero_le (2^b))

theorem one (b : ℕ) : Sized b 1 := by
  simpa using nat (one_le_pow₀ (n := b) (by decide : 1 ≤ (2:ℕ)))

theorem neg (h : Sized b x) : Sized b (-x) := by
  obtain ⟨n,d,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨-n,d,h₁,by simp [h₂,neg_div],by simpa using h₃,h₄⟩

theorem inv (h : Sized b x) : Sized b x⁻¹ := by
  obtain ⟨n,d,h₁,h₂,h₃,h₄⟩ := h
  by_cases hn : n = 0
  · rw [h₂,hn]; simpa using zero b
  exact ⟨d,n,hn,by simp [h₂],h₄,h₃⟩

theorem mul (h : Sized b x) (k : Sized c y) : Sized (b+c) (x*y) := by
  obtain ⟨n,d,hd,hx,hn,hu⟩ := h
  obtain ⟨m,e,he,hy,hm,hv⟩ := k
  exact ⟨n*m,d*e,mul_ne_zero hd he,by simp [hx,hy,div_mul_div_comm],
    by rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hn hm,
    by rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hu hv⟩

theorem div (h : Sized b x) (k : Sized c y) : Sized (b+c) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

theorem add (h : Sized b x) (k : Sized c y) : Sized (b+c+1) (x+y) := by
  obtain ⟨n,d,hd,hx,hn,hu⟩ := h
  obtain ⟨m,e,he,hy,hm,hv⟩ := k
  refine ⟨n*e+d*m,d*e,mul_ne_zero hd he,?_,?_,?_⟩
  · rw [hx,hy,div_add_div _ _ (by exact_mod_cast hd : (d:ℚ) ≠ 0)
      (by exact_mod_cast he : (e:ℚ) ≠ 0)]
    push_cast
    ring
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,pow_succ,pow_add,mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hn hv) (Nat.mul_le_mul hu hm)
  rw [Int.natAbs_mul,pow_succ,pow_add]
  exact (Nat.mul_le_mul hu hv).trans (by omega)

theorem sub (h : Sized b x) (k : Sized c y) : Sized (b+c+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem pow (h : Sized b x) (n : ℕ) : Sized (n*b) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul h

theorem sum {I : Type} (S : Finset I) {f : I → ℚ} (h : ∀ i ∈ S, Sized b (f i)) :
    Sized (S.card*(b+1)) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | insert i S hi ih =>
    rw [sum_insert hi,add_comm (f i),card_insert_of_notMem hi,Nat.succ_mul,← add_assoc]
    exact (ih (fun j hj => h j (mem_insert_of_mem hj))).add (h i (mem_insert_self _ _))

end Sized
end Juntas.Numeric
