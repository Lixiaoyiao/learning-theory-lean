import Juntas.Affine

/-! Separation of the three small integer digits. The integer
displacements are bounded before any reduction modulo q. -/
noncomputable section
open Finset
namespace Juntas
def tripleLaw {E : Type} [Fintype E] (μ : Law E) := μ.prodLaw (μ.prodLaw μ)
def tripleMap {E X : Type} (v : E → X) (z : Tri E) : Tri X := (v z.1,v z.2.1,v z.2.2)
def rep3 {E : Type} (e : E) : Tri E := (e,e,e)

theorem triple_point {E : Type} [Fintype E] (μ : Law E) (z : E) :
    (tripleLaw μ).w (rep3 z) = (μ.w z)^3 := by
  simp only [tripleLaw,Law.prodLaw,rep3]; ring

namespace LWE
structure Noise (E : Type) [Fintype E] (B : ℕ) where
  μ : Law E
  digit : E → ℤ
  z : E
  bound : ∀ e, (digit e).natAbs ≤ B
  zero : ∀ e, digit e = 0 ↔ e = z

variable {E : Type} [Fintype E] {B C : ℕ}

def radix (C : ℕ) (e : Tri ℤ) : ℤ := e.1 + C*e.2.1 + (C:ℤ)^2*e.2.2

def offset (C : ℕ) (D : ℤ) (e : Tri ℤ) :=
  e.2.2 - radix C e * e.2.1 + D * radix C e ^ 2

namespace Noise
variable (σ : Noise E B)

def p := σ.μ.w σ.z
def digits := tripleMap σ.digit

theorem abs_digit (e : E) : |σ.digit e| ≤ (B:ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast σ.bound e

@[simp] theorem at_z : σ.digit σ.z = 0 := (σ.zero _).mpr rfl
@[simp] theorem digits_z : σ.digits (rep3 σ.z) = (0,0,0) := by simp [digits,tripleMap,rep3]

theorem radix_zero (hb : 2*B < C) (e : Tri E) :
    radix C (σ.digits e) = 0 ↔ e = rep3 σ.z := by
  have hc : (0:ℤ) < C := by omega
  have hl (x : E) (h : (C:ℤ) ∣ σ.digit x) : x = σ.z := by
    apply (σ.zero x).mp
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by have := σ.bound x; omega)
  rcases e with ⟨x,y,z⟩
  constructor
  · simp only [radix,digits,tripleMap]
    intro h
    have hx := hl x ⟨-σ.digit y-C*σ.digit z,by linarith⟩
    subst x
    rw [σ.at_z] at h
    have hh : σ.digit y + C*σ.digit z = 0 := by
      apply mul_left_cancel₀ hc.ne'
      linarith
    have hy := hl y ⟨-σ.digit z,by linarith⟩
    subst y
    rw [σ.at_z,zero_add] at hh
    have hz := (σ.zero z).mp ((mul_eq_zero.mp hh).resolve_left hc.ne')
    subst z
    rfl
  intro he
  rw [he]
  simp [radix]

theorem radix_lt (hb : 2*B < C) (e : Tri E) :
    |radix C (σ.digits e)| < (C:ℤ)^3 := by
  have hc : (1:ℤ) ≤ C := by omega
  have hh (x : E) : |σ.digit x| ≤ (C:ℤ)-1 := (σ.abs_digit _).trans (by omega)
  rcases e with ⟨x,y,z⟩
  unfold radix digits tripleMap
  dsimp only
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) le_rfl) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (C:ℤ) by omega),abs_of_nonneg (sq_nonneg (C:ℤ))]
  linarith only [hh x,mul_le_mul_of_nonneg_left (hh y) (by omega : (0:ℤ) ≤ C),
    mul_le_mul_of_nonneg_left (hh z) (sq_nonneg (C:ℤ))]

theorem plain_lt (hb : 2*B < C) (e : Tri E) :
    |offset C 0 (σ.digits e)| < 2*(C:ℤ)^4 := by
  have hc : (1:ℤ) ≤ C := by omega
  have hl : (C:ℤ) ≤ (C:ℤ)^4 := le_self_pow₀ hc (by decide)
  rw [offset,zero_mul,add_zero]
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  rw [abs_mul]
  have hx : |(σ.digits e).2.1| ≤ (C:ℤ) := (σ.abs_digit e.2.1).trans (by omega)
  have hz : |(σ.digits e).2.2| < (C:ℤ) := lt_of_le_of_lt (σ.abs_digit e.2.2) (by omega)
  have he := mul_le_mul (σ.radix_lt hb e).le hx (abs_nonneg _) (by positivity)
  linarith

end Noise
end LWE
end Juntas
