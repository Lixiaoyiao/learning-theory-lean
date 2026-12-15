import Juntas.GaussCoefficients
import Juntas.RatSize

/-! Explicit polynomial bounds for the bit lengths of every Taylor
coefficient and the resulting approximate mass. The precision also
counts the extra digits needed by powering. -/
open Finset
namespace Juntas.Numeric

def arcBits (n : ℕ) := n*((2*n+1)*239+(2*n+1)+1)
def circleBits (n : ℕ) := (16+arcBits (n+6))+(4+arcBits (n+6))+1
def expBits (p b : ℕ) := (p+1)*(p*b+p^2+1)
def argBits (p L b : ℕ) := circleBits p+(2*L+b+divisor L)
def coeffBits (p L b : ℕ) :=
  divisor L * expBits (precision p L) (argBits (precision p L) L b)

theorem arc_size {x : ℚ} (hx : Sized 239 x) (n : ℕ) :
    Sized (arcBits n) (arcSum x n) := by
  have hh (j : ℕ) (hj : j ∈ range n) : Sized ((2*n+1)*239+(2*n+1))
      ((-1:ℚ)^j * x^(2*j+1) / (2*j+1:ℕ)) := by
    have h₀ : Sized 0 ((-1:ℚ)^j) := by simpa using ((Sized.one 0).neg.pow j)
    have hu := Nat.le_of_lt (mem_range.mp hj)
    exact ((h₀.mul (hx.pow (2*j+1))).div (Sized.number (2*j+1))).mono (by omega)
  simpa only [arcBits,card_range,arcSum] using Sized.sum (range n) hh

theorem circle_size (p : ℕ) : Sized (circleBits p) (circular p) := by
  have h₁ : Sized 239 (5:ℚ)⁻¹ := ((Sized.number 5).mono (by decide : 5 ≤ 239)).inv
  have h₂ : Sized 239 (239:ℚ)⁻¹ := (Sized.number 239).inv
  have ha := ((Sized.number 16).mul (arc_size h₁ (p+6))).sub
    ((Sized.number 4).mul (arc_size h₂ (p+6)))
  simpa only [Nat.cast_ofNat] using ha

theorem factorial_size {i p : ℕ} (hi : i ≤ p) : Sized (p^2) (i.factorial:ℚ) := by
  apply Sized.nat
  refine (Nat.factorial_le hi).trans ((Nat.factorial_le_pow p).trans ?_)
  rw [sq,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le p

theorem exp_size {x : ℚ} {b : ℕ} (hx : Sized b x) (p : ℕ) :
    Sized (expBits p b) (series x p) := by
  have hh (i : ℕ) (hi : i ∈ range (p+1)) : Sized (p*b+p^2) (x^i / i.factorial) := by
    have he := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact ((hx.pow i).mono (Nat.mul_le_mul_right b he)).div (factorial_size he)
  simpa only [expBits,card_range,series] using Sized.sum (range (p+1)) hh

theorem clip_size {x : ℚ} {b : ℕ} (hx : Sized b x) : Sized b (clip x) := by
  unfold clip
  rcases le_total x 0 with hh|hh
  · rw [max_eq_left hh,min_eq_right zero_le_one]; exact Sized.zero _
  rw [max_eq_right hh]
  rcases le_total x 1 with hu|hu
  · rw [min_eq_right hu]; exact hx
  rw [min_eq_left hu]; exact Sized.one _

theorem arg_size {b L : ℕ} {V : ℚ} (hv : Sized b V) (i : Small L) (p : ℕ) :
    Sized (argBits p L b) (arg V i.val p L) := by
  have hi : Sized L (i.val:ℚ) :=
    Sized.integer ((small_bound i).trans Nat.lt_two_pow_self.le)
  exact (circle_size p).neg.mul (((hi.pow 2).div hv).div (Sized.number _))

theorem coeff_size {b L : ℕ} {V : ℚ} (hv : Sized b V) (i : Small L) (p : ℕ) :
    Sized (coeffBits p L b) (coeff V p L i.val) := by
  simp only [coeff]
  split
  · exact Sized.one _
  exact (clip_size (exp_size (arg_size hv i _) _)).pow _

end Juntas.Numeric
