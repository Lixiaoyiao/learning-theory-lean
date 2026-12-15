import Juntas.Binary

/-! Exact cardinality estimates, avoiding floating-point entropy calculations. -/
open Finset
open scoped Classical
namespace Juntas

def ball (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) := univ.filter fun x : Cube ι => wt x ≤ t

/-- A generating-function bound for a Hamming ball. -/
theorem ball_bound (ι : Type) [Fintype ι] [DecidableEq ι] (t q : ℕ) (hq : 1 ≤ q) :
    (ball ι t).card * q ^ Fintype.card ι ≤ q^t * (1+q)^Fintype.card ι := by
  let w (x : Bool) := if x then 1 else q
  have h (x : Cube ι) : q^wt x * (∏ i, w (x i)) = q^Fintype.card ι := by
    rw [wt_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
    have he (i : ι) : q ^ (if x i then 1 else 0) * w (x i) = q := by
      cases x i <;> simp [w]
    simp_rw [he]
    rw [prod_const,card_univ]
  have ht : (∑ x : Cube ι, ∏ i, w (x i)) = (1+q)^Fintype.card ι := by
    rw [← Fintype.prod_sum (fun _ : ι => w)]
    simp [w,add_comm]
  calc
    _ = ∑ _x ∈ ball ι t, q^Fintype.card ι := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ x ∈ ball ι t, q^t * (∏ i, w (x i)) := by
      apply sum_le_sum
      intro x hx
      rw [← h x]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (mem_filter.mp hx).2)
    _ ≤ ∑ x : Cube ι, q^t * (∏ i, w (x i)) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← mul_sum,ht]

/-- Used to construct the shear matrix of Lemma 6. -/
theorem small_ball_power (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    (ball ι t).card ^ 8 ≤ 2 ^ (32*t + Fintype.card ι) := by
  let n := Fintype.card ι
  have h := Nat.pow_le_pow_left (ball_bound ι t 16 (by decide)) 8
  rw [mul_pow,mul_pow] at h
  have he : (1+16:ℕ)^8 ≤ 2 * 16^8 := by decide
  have h' : ((1+16:ℕ)^n)^8 ≤ 2^n * (16^n)^8 := by
    simpa only [mul_pow,← pow_mul,Nat.mul_comm 8 n] using Nat.pow_le_pow_left he n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((16:ℕ)^n)^8 by positivity)
  apply le_trans h
  change ((16:ℕ)^t)^8 * ((1+16:ℕ)^n)^8 ≤ 2^(32*t+n) * (16^n)^8
  rw [pow_add, mul_assoc,show (2:ℕ)^(32*t) = (16^t)^8 by
    rw [← pow_mul,Nat.mul_comm t 8,pow_mul,pow_mul]
    rfl]
  exact Nat.mul_le_mul_left _ h'

theorem volume_room (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (t : ℕ) (ht : 64*t ≤ Fintype.card α + Fintype.card β)
    (hw : 31*(Fintype.card α + Fintype.card β) ≤ 64*Fintype.card β)
    (hp : 0 < Fintype.card β) :
    (ball α t).card * (ball β t).card < 2 ^ Fintype.card β := by
  have h := Nat.mul_le_mul (small_ball_power α t) (small_ball_power β t)
  rw [← mul_pow,← pow_add] at h
  by_contra! h'
  have ht' := (Nat.pow_le_pow_left h' 8).trans h
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ht'
  omega

end Juntas
