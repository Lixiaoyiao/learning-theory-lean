import Juntas.SparseRows
import Juntas.TwentySixLower

/-! Exact conversion of parity noise to the dyadic challenge rate.
The extra coin is independent of the planted support. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding
variable {p η : ℝ} {k u : ℕ}

def oddNoise (p : ℝ) (k : ℕ) := (1-(1-2*p)^k)/2

theorem odd_range (hp : 0 ≤ p) (ht : p ≤ 1/2) (k : ℕ) :
    0 ≤ oddNoise p k ∧ oddNoise p k ≤ k*p := by
  unfold oddNoise
  have h₀ : 0 ≤ 1-2*p := by linarith
  have h₁ := pow_le_one₀ h₀ (show 1-2*p ≤ 1 by linarith) (n := k)
  have h₂ := one_add_mul_le_pow (show -2 ≤ -(2*p) by linarith) k
  rw [← sub_eq_add_neg] at h₂
  constructor <;> linarith

def extra (p η : ℝ) (k : ℕ) := (η-oddNoise p k)/(1-2*oddNoise p k)

structure Valid (p η : ℝ) (k : ℕ) : Prop where
  nonneg : 0 ≤ p
  small : p ≤ 1/2
  below : k*p ≤ η
  low : η < 1/2

namespace Valid
variable (h : Valid p η k)
include h

theorem target_pos : 0 ≤ η := le_trans (mul_nonneg (by positivity) h.nonneg) h.below
theorem target_le : η ≤ 1 := by linarith [h.low]
theorem denom_pos : 0 < 1-2*oddNoise p k := by
  linarith [(odd_range h.nonneg h.small k).2,h.below,h.low]
theorem extra_pos : 0 ≤ extra p η k :=
  div_nonneg (sub_nonneg.mpr ((odd_range h.nonneg h.small k).2.trans h.below)) h.denom_pos.le
theorem extra_le : extra p η k ≤ 1 := by
  rw [extra,div_le_one h.denom_pos]
  linarith [(odd_range h.nonneg h.small k).2,h.below,h.low]
theorem adjustment :
    (1-2*p)^k * (1-2*extra p η k) = 1-2*η := by
  have he : (1-2*p)^k = 1-2*oddNoise p k := by unfold oddNoise; ring
  rw [he,extra]
  have := h.denom_pos
  field_simp
  ring

end Valid

def dyadic (u : ℕ) := 1/(2:ℝ)^(2*u)

theorem appropriate (hu : 6 ≤ u) (hk : k ≤ 8*u) : Valid (rate u) (dyadic u) k := by
  have ha : 8*u ≤ 2^u := by
    clear hk
    induction u,hu using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have he : dyadic u < 1/2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    exact lt_of_eq_of_lt (pow_one (2:ℝ)).symm (pow_lt_pow_right₀ (by norm_num) (by omega))
  refine ⟨(rate_positive _).le,?_,?_,he⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(2*u))
      (pow_le_pow_right₀ (by norm_num) (by omega))) he.le
  rw [rate,dyadic,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show 3*u=u+2*u by omega,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.trans ha) (by positivity)

end Juntas.XOR
