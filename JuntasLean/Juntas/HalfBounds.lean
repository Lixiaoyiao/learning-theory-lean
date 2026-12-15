import Juntas.Geometry
import Juntas.Condition

/-! Numerical form of the reserve inequality. -/
noncomputable section
namespace Juntas.LWE
variable {B C H q : ℕ} {E : Type} [Fintype E] (σ : Noise E B)
  (m : Moduli B C H q)

def tolerance (C : ℕ) (p : ℝ) := 4*radius C/p^3/(C:ℝ)^23

theorem Noise.p_le : σ.p ≤ 1 := σ.μ.w_le_one _

include m in
theorem C_real : (64:ℝ) ≤ C := by exact_mod_cast m.big

theorem p_pos (hc : 0 < C) (hp : 1/(2*C:ℝ) ≤ σ.p) : 0 < σ.p :=
  lt_of_lt_of_le (by positivity) hp

include m in
theorem tolerance_small {p : ℝ} (hp : 1/(2*C:ℝ) ≤ p) :
    1000 * tolerance C p ≤ p^9 := by
  have hc : (0:ℝ) < C := by linarith [C_real m]
  have he : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hh : 1 ≤ p*(2*C) := (div_le_iff₀ (by positivity)).mp hp
  have hh' := one_le_pow₀ (n := 12) hh
  rw [mul_pow,mul_pow] at hh'
  have hg : (64:ℝ)^7 ≤ (C:ℝ)^7 := pow_le_pow_left₀ (by norm_num) (C_real m) _
  have h : (8000:ℝ) * 2^12 ≤ (C:ℝ)^7 := by norm_num at hg ⊢; linarith
  have hlarge : (8000:ℝ) ≤ p^12*(C:ℝ)^19 := by
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ p^12*(C:ℝ)^12 by positivity)
    linarith
  unfold tolerance radius
  push_cast
  field_simp
  linarith only [hlarge]

include m in
theorem tolerance_bound {p : ℝ} (hp : 1/(2*C:ℝ) ≤ p) :
    tolerance C p ≤ 64/(C:ℝ)^16 := by
  have hc : (0:ℝ) < C := by linarith [C_real m]
  have he : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hh : 1 ≤ p*(2*C) := (div_le_iff₀ (by positivity)).mp hp
  have hh' := one_le_pow₀ (n := 3) hh
  unfold tolerance radius
  push_cast
  field_simp
  linarith only [hh']

include m in
theorem tolerance_range (hp : 1/(2*C:ℝ) ≤ σ.p) :
    0 ≤ tolerance C σ.p ∧ tolerance C σ.p ≤ 1/2 := by
  have hc : 0 < C := by have := m.big; omega
  have ht := p_pos σ hc hp
  constructor
  · unfold tolerance; positivity
  have hh := pow_le_one₀ ht.le σ.p_le (n := 9)
  linarith [tolerance_small m hp]

end Juntas.LWE
