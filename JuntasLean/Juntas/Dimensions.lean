import Juntas.Moduli
import Juntas.ErrorLaw
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-! Integer choices in Appendix C. All binary logarithms are rounded
using Nat.log or Nat.clog, with the rounding direction explicit. -/
noncomputable section
namespace Juntas.LWE

def widthBound (d : ℕ) := d^10
def cBits (d : ℕ) := 1 + Nat.log 2 (2*widthBound d)
def base (d : ℕ) := 2^cBits d
def qBits (d : ℕ) := cBits d * 40
def modulus (d : ℕ) := (base d)^40
def halfMod (d : ℕ) := modulus d / 2
def finitePrecision (d : ℕ) := 2^(2*d^2)
def truncRadius (d : ℕ) := d^8

instance base_neZero (d : ℕ) : NeZero (base d) := ⟨by unfold base; positivity⟩
instance modulus_neZero (d : ℕ) : NeZero (modulus d) := ⟨by unfold modulus base; positivity⟩

theorem bit_length (d : ℕ) : modulus d = 2^qBits d := by
  rw [modulus,base,qBits,pow_mul]

theorem base_bounds {d : ℕ} (hd : 2 ≤ d) :
    2*widthBound d < base d ∧ base d ≤ 4*widthBound d := by
  have hp : 0 < d := by omega
  have hb : 2*widthBound d ≠ 0 := by unfold widthBound; positivity
  rw [base,cBits,add_comm]
  constructor
  · exact Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ]
  linarith [Nat.pow_log_le_self 2 hb]

theorem size_parameters {d : ℕ} (hd : 2 ≤ d) :
    Moduli (widthBound d) (base d) (halfMod d) (modulus d) := by
  refine ⟨⟨cBits d,rfl⟩,?_,(base_bounds hd).1,rfl,?_⟩
  · have hx : 2^10 ≤ widthBound d := Nat.pow_le_pow_left hd 10
    have := (base_bounds hd).1
    omega
  · have h : 2 ∣ base d := by
      rw [base,cBits,pow_add,pow_one]
      exact dvd_mul_right _ _
    have hh : 2 ∣ modulus d := dvd_pow h (by decide)
    exact (Nat.mul_div_cancel' hh).symm

theorem error_size {d k : ℕ} (hd : 6 ≤ d) (hk : k ≤ d) :
    2*halfRange (truncRadius d) k ≤ widthBound d := by
  have hh : 2*(2*k+1) ≤ d^2 := by nlinarith
  unfold halfRange truncRadius widthBound
  rw [← mul_assoc,show 10 = 2+8 by rfl,pow_add]
  exact Nat.mul_le_mul_right _ hh

theorem base_poly {d : ℕ} (hd : 2 ≤ d) : modulus d ≤ d^480 := by
  have h : base d ≤ d^12 := by
    apply le_trans (base_bounds hd).2
    rw [widthBound,show 12 = 2+10 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  rw [modulus,show 480 = 12*40 by rfl,pow_mul]
  exact Nat.pow_le_pow_left h _

set_option exponentiation.threshold 512 in
theorem bits_bound {d : ℕ} (hd : 2 ≤ d) :
    qBits d ≤ 480 * (Nat.log 2 d + 1) := by
  have h : 2^qBits d ≤ 2^(480 * (Nat.log 2 d+1)) := by
    rw [← bit_length,mul_comm 480,pow_mul]
    exact (base_poly hd).trans (Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end Juntas.LWE
